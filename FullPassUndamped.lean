module

public import FullPassDrift
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-! # The Gaussian drift estimate when the total drift vanishes -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open MeasureTheory
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- The Hermitian part of a unitary exponential is the matrix cosine. -/
theorem unitary_exp_hermitian_part {d : ℕ} {A : Mat d} (hA : IsSelfAdjoint A) :
    (1 / 2 : ℝ) • (NormedSpace.exp (Complex.I • A) + star (NormedSpace.exp (Complex.I • A))) =
      cfc Real.cos A := by
  let f (z : ℂ) := Complex.exp (Complex.I * z)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hn : IsStarNormal (Complex.I • A) := by
    rw [isStarNormal_iff, commute_iff_eq]
    simp only [star_smul, hA.star_eq, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]
  have hid : cfc f A = NormedSpace.exp (Complex.I • A) := by
    rw [← CFC.complex_exp_eq_normedSpace_exp hn, ← cfc_comp_smul Complex.I Complex.exp A]
    rfl
  rw [← hid, ← cfc_star, ← cfc_add A f (fun z ↦ star (f z)) hf.continuousOn
    (continuous_star.comp hf).continuousOn, ← cfc_smul (1/2 : ℝ) (fun z ↦ f z + star (f z)) A
    (show ContinuousOn (fun z ↦ f z + star (f z)) _ by fun_prop),
    cfc_real_eq_complex Real.cos hA]
  apply cfc_congr
  intro z hz
  have hz' := SpectrumRestricts.real_iff.mp hA.spectrumRestricts z hz
  change (1 / 2 : ℝ) • (f z + star (f z)) = (Real.cos z.re : ℂ)
  have hRe : (f z).re = Real.cos z.re := by
    change (Complex.exp (Complex.I * z)).re = _
    conv_lhs => rw [hz', mul_comm]
    exact Complex.exp_ofReal_mul_I_re z.re
  apply Complex.ext
  · simp only [Complex.smul_re, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re, hRe,
      smul_eq_mul]
    ring
  · simp only [Complex.smul_im, Complex.add_im, Complex.star_def, Complex.conj_im, Complex.ofReal_im,
      add_neg_cancel, smul_zero]

theorem dampedGaussian_zero {n d : ℕ} (X : Fin n → Mat d) (hX : ∀ i, IsSelfAdjoint (X i)) :
    dampedGaussian 0 X = ∫ g, cfc Real.cos (gaussianSeries X g) ∂gaussianLaw n := by
  let F (g : Fin n → ℝ) := NormedSpace.exp (Complex.I • gaussianSeries X g)
  have hi : Integrable F (gaussianLaw n) := by
    simpa only [F, neg_zero, zero_add] using damped_exp_integrable (L := 0) le_rfl hX
  have hs : Integrable (fun g ↦ star (F g)) (gaussianLaw n) :=
    (starL' ℝ (A := Mat d)).toContinuousLinearMap.integrable_comp hi
  have h := (dampedGaussian_selfAdjoint (L := (0 : Mat d)) (.zero _) hX).star_eq
  simp only [dampedGaussian, neg_zero, zero_add] at h ⊢
  change star (∫ g, F g ∂gaussianLaw n) = _ at h
  have hstar : (∫ g, star (F g) ∂gaussianLaw n) = star (∫ g, F g ∂gaussianLaw n) :=
    (starL' ℝ (A := Mat d)).integral_comp_comm F
  calc
    _ = (1 / 2 : ℝ) • ((∫ g, F g ∂gaussianLaw n) + ∫ g, star (F g) ∂gaussianLaw n) := by
      rw [hstar, h]
      change (∫ g, F g ∂gaussianLaw n) = _
      module
    _ = ∫ g, (1 / 2 : ℝ) • (F g + star (F g)) ∂gaussianLaw n := by rw [integral_smul, integral_add hi hs]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun g ↦
      unitary_exp_hermitian_part (gaussianSeries_selfAdjoint hX g))

/-- The zero-drift case of the two Gaussian inequalities for the noncommuting coefficients. -/
theorem zero_drift_gaussian_gaps {q : ℝ} (hq : 0 ≤ q) (hqπ : q < Real.pi ^ 2) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n d : ℕ} (X : Fin n → Mat d),
      (∀ i, IsSelfAdjoint (X i)) → (∑ i, X i ^ 2) ≤ q • (1 : Mat d) →
      a • driftEnergy 0 X ≤ 1 - dampedGaussian 0 X ∧ b • (1 : Mat d) ≤ 1 + dampedGaussian 0 X := by
  obtain ⟨a, ha, b, hb, h⟩ := gaussian_cosine_gaps hq hqπ
  refine ⟨a, ha, b, hb, ?_⟩
  intro n d X hX hQ
  have hP : lowProjection (0 : Mat d) = 1 := by
    rw [lowProjection, cfc_apply_zero]
    simp
  have hI : highInverse (0 : Mat d) = 0 := by
    rw [highInverse, cfc_apply_zero]
    simp
  simpa only [driftEnergy, hP, hI, add_zero, sub_self, mul_zero, zero_mul, zero_add, one_mul,
    mul_one, ← pow_two, dampedGaussian_zero X hX] using h X hX hQ

end
end SquareRootBoundary.FullPass
