module

public import RayleighBounds
public import FullPassMoments
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Dissipation for the matrix exponential with Hermitian Gaussian forcing -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Energy MeasureTheory
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

private def evalAt {d : ℕ} (v : Vec d) : Mat d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    (LinearMap.restrictScalars ℝ
      ((ContinuousLinearMap.apply ℂ (Vec d) v).toLinearMap.comp op.toAlgEquiv.toLinearMap))

/-- Evolution from a deterministic input for one realization of the skew forcing. -/
def evolution {d : ℕ} (L Z : Mat d) (v : Vec d) (t : ℝ) : Vec d :=
  op (NormedSpace.exp (t • (-L + Complex.I • Z))) v

theorem evolution_deriv {d : ℕ} (L Z : Mat d) (v : Vec d) (t : ℝ) :
    HasDerivAt (evolution L Z v) (op (-L + Complex.I • Z) (evolution L Z v t)) t := by
  let A := -L + Complex.I • Z
  have h := (evalAt v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  change HasDerivAt (evolution L Z v) (op (A * NormedSpace.exp (t • A)) v) t at h
  rw [map_mul] at h
  exact h

private theorem im_inner_apply_eq_zero {d : ℕ} {Z : Mat d} (hZ : IsSelfAdjoint Z) (v : Vec d) :
    (inner ℂ v (op Z v)).im = 0 := by
  have hself := hZ.map op
  have h := ContinuousLinearMap.adjoint_inner_right (op Z) v v
  change inner ℂ v (star (op Z) v) = _ at h
  rw [hself.star_eq] at h
  have h' := inner_conj_symm (𝕜 := ℂ) (op Z v) v
  rw [← h] at h'
  have him := congrArg Complex.im h'
  change -(inner ℂ v (op Z v)).im = _ at him
  linarith

theorem evolution_norm_sq_deriv {d : ℕ} (L : Mat d) {Z : Mat d} (hZ : IsSelfAdjoint Z)
    (v : Vec d) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖evolution L Z v s‖ ^ 2)
      (-2 * (rayleigh (evolution L Z v t) L).re) t := by
  let w := evolution L Z v t
  let _ := InnerProductSpace.rclikeToReal ℂ (Vec d)
  have h := (evolution_deriv L Z v t).norm_sq
  rw [real_inner_eq_re_inner ℂ] at h
  change HasDerivAt _ (2 * (inner ℂ w (op (-L + Complex.I • Z) w)).re) t at h
  change HasDerivAt _ (-2 * (inner ℂ w (op L w)).re) t
  simpa only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, inner_add_right,
    inner_neg_right, inner_smul_right, Complex.add_re, Complex.neg_re, Complex.I_mul_re,
    im_inner_apply_eq_zero hZ w, neg_zero, add_zero, mul_neg, neg_mul] using h

theorem evolution_energy_identity {d : ℕ} (L : Mat d) {Z : Mat d} (hZ : IsSelfAdjoint Z)
    (v : Vec d) (t : ℝ) :
    ‖evolution L Z v t‖ ^ 2 + 2 * (∫ s in 0..t, (rayleigh (evolution L Z v s) L).re) =
      ‖v‖ ^ 2 := by
  have hc : Continuous (evolution L Z v) :=
    continuous_iff_continuousAt.mpr fun s ↦ (evolution_deriv L Z v s).continuousAt
  have hr : Continuous (fun s ↦ (rayleigh (evolution L Z v s) L).re) :=
    Complex.continuous_re.comp (hc.inner (𝕜 := ℂ) ((op L).continuous.comp hc))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ ↦ evolution_norm_sq_deriv L hZ v s)
    ((continuous_const.mul hr).intervalIntegrable 0 t)
  have hzero : evolution L Z v 0 = v := by simp [evolution]
  rw [hzero, intervalIntegral.integral_const_mul] at h
  linarith

theorem evolution_norm_le {d : ℕ} {L Z : Mat d} (hL : 0 ≤ L) (hZ : IsSelfAdjoint Z)
    (v : Vec d) {t : ℝ} (ht : 0 ≤ t) : ‖evolution L Z v t‖ ≤ ‖v‖ := by
  have h := evolution_energy_identity L hZ v t
  have hn := intervalIntegral.integral_nonneg (μ := volume) ht
    (fun s _ ↦ ray_nonneg hL (evolution L Z v s))
  nlinarith [norm_nonneg (evolution L Z v t), norm_nonneg v]

/-- The exact squared-distance identities for both ends of the spectrum. -/
theorem evolution_deficits {d : ℕ} (L : Mat d) {Z : Mat d} (hZ : IsSelfAdjoint Z) (v : Vec d) :
    let u := evolution L Z v
    let e := ∫ s in (0 : ℝ)..1, (rayleigh (u s) L).re
    2 * (‖v‖ ^ 2 - (inner ℂ v (u 1)).re) = ‖v - u 1‖ ^ 2 + 2 * e ∧
    2 * (‖v‖ ^ 2 + (inner ℂ v (u 1)).re) = ‖v + u 1‖ ^ 2 + 2 * e := by
  intro u e
  have h := evolution_energy_identity L hZ v 1
  change ‖u 1‖ ^ 2 + 2 * e = ‖v‖ ^ 2 at h
  rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)]
  change 2 * (‖v‖ ^ 2 - _) = ‖v‖ ^ 2 - 2 * (inner ℂ v (u 1)).re + ‖u 1‖ ^ 2 + 2 * e ∧
    2 * (‖v‖ ^ 2 + _) = ‖v‖ ^ 2 + 2 * (inner ℂ v (u 1)).re + ‖u 1‖ ^ 2 + 2 * e
  constructor <;> linarith

end
end SquareRootBoundary.FullPass
