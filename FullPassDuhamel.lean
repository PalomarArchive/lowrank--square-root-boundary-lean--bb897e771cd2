module

public import FullPassHeat
public import FullPassGaussianExpansion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Ordered integral expansion for arbitrary dissipative drift -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open MeasureTheory Filter
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

private def flow {d : ℕ} (A : Mat d) (t : ℝ) := NormedSpace.exp (t • A)

private theorem continuous_flow {d : ℕ} (A : Mat d) : Continuous (flow A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

/-- Insert a matrix at the latest perturbation time and integrate its position. -/
def orderedIntegral {d : ℕ} (A B : Mat d) (f : ℝ → Mat d) (t : ℝ) : Mat d :=
  ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t-s) • A) * B * f s

private theorem continuous_orderedIntegral {d : ℕ} (A B : Mat d) {f : ℝ → Mat d}
    (hf : Continuous f) : Continuous (orderedIntegral A B f) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (s := id) _ continuous_id
  change Continuous fun x : ℝ × ℝ ↦ flow A (x.1-x.2) * B * f x.2
  exact (((continuous_flow A).comp (continuous_fst.sub continuous_snd)).mul continuous_const).mul
    (hf.comp continuous_snd)

/-- Variation of constants, with the matrix factors kept in chronological order. -/
theorem duhamel {d : ℕ} (A B : Mat d) (t : ℝ) :
    NormedSpace.exp (t • (A+B)) = NormedSpace.exp (t • A) +
      orderedIntegral A B (fun s ↦ NormedSpace.exp (s • (A+B))) t := by
  let u (s : ℝ) := flow A (t-s) * flow (A+B) s
  let g (s : ℝ) := flow A (t-s) * B * flow (A+B) s
  have hd (s : ℝ) : HasDerivAt u (g s) s := by
    have harg : HasDerivAt (fun r : ℝ ↦ t-r) (-1 : ℝ) s := by
      simpa only [id_eq] using (hasDerivAt_id s).const_sub t
    have h₁ := (hasDerivAt_exp_smul_const A (t-s)).scomp s harg
    have h := h₁.mul (hasDerivAt_exp_smul_const' (A+B) s)
    have he : ((-1 : ℝ) • (flow A (t-s) * A)) * flow (A+B) s +
        flow A (t-s) * ((A+B) * flow (A+B) s) = g s := by
      dsimp only [g]
      rw [neg_one_smul, neg_mul, add_mul, mul_add, mul_assoc, mul_assoc]
      abel
    rw [← he]
    exact h
  have hg : Continuous g := (((continuous_flow A).comp (continuous_const.sub continuous_id)).mul
    continuous_const).mul (continuous_flow _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ ↦ hd s) (hg.intervalIntegrable 0 t)
  change orderedIntegral A B (flow (A+B)) t = _ at h
  simp only [u, flow, sub_self, zero_smul, NormedSpace.exp_zero, one_mul, sub_zero, mul_one] at h
  change flow (A+B) t = flow A t + orderedIntegral A B (flow (A+B)) t
  rw [h]
  dsimp only [flow]
  abel

/-- The approximation keeping at most k−1 ordered insertions, with zero at k=0. -/
def orderedApprox {d : ℕ} (A B : Mat d) : ℕ → ℝ → Mat d
  | 0 => fun _ ↦ 0
  | k+1 => fun t ↦ NormedSpace.exp (t • A) + orderedIntegral A B (orderedApprox A B k) t

theorem continuous_orderedApprox {d : ℕ} (A B : Mat d) (k : ℕ) : Continuous (orderedApprox A B k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact (continuous_flow A).add (continuous_orderedIntegral A B ih)

private theorem orderedIntegral_sub {d : ℕ} (A B : Mat d) {f g : ℝ → Mat d}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    orderedIntegral A B f t - orderedIntegral A B g t = orderedIntegral A B (f-g) t := by
  have h : Continuous (fun s ↦ flow A (t-s) * B) :=
    ((continuous_flow A).comp (continuous_const.sub continuous_id)).mul continuous_const
  unfold orderedIntegral
  simp only [Pi.sub_apply, mul_sub]
  exact (intervalIntegral.integral_sub ((h.mul hf).intervalIntegrable _ _)
    ((h.mul hg).intervalIntegrable _ _)).symm

/-- The Dyson remainder at time t has the factorial bound without a factor exp(‖L‖).
It applies to every Hermitian forcing and every positive drift. -/
theorem orderedApprox_error {d : ℕ} {L Z : Mat d} (hL : 0 ≤ L) (hZ : IsSelfAdjoint Z)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • (-L + Complex.I • Z)) - orderedApprox (-L) (Complex.I • Z) k t‖ ≤
      ‖Z‖^k * t^k / k.factorial := by
  let A := -L
  let B := Complex.I • Z
  have hu (s : ℝ) (hs : 0 ≤ s) : ‖flow (A+B) s‖ ≤ 1 := by
    have h := norm_damped_exp_le (smul_nonneg hs hL)
      (IsSelfAdjoint.smul (IsSelfAdjoint.all s) hZ)
    simpa only [flow, A, B, smul_add, smul_neg, smul_comm s Complex.I] using h
  have hheat (s : ℝ) (hs : 0 ≤ s) : ‖flow A s‖ ≤ 1 := by
    have h := norm_damped_exp_le (d := d) (Z := 0) (smul_nonneg hs hL) (.zero _)
    simpa only [flow, A, smul_neg, smul_zero, add_zero] using h
  have hB : ‖B‖ = ‖Z‖ := by simp [B, norm_smul]
  change ‖flow (A+B) t - orderedApprox A B k t‖ ≤ _
  induction k generalizing t with
  | zero => simpa [orderedApprox] using hu t ht
  | succ k ih =>
    let E := flow (A+B) - orderedApprox A B k
    have hE := (continuous_flow (A+B)).sub (continuous_orderedApprox A B k)
    have heq : flow (A+B) t - orderedApprox A B (k+1) t = orderedIntegral A B E t := by
      change flow (A+B) t - (flow A t + orderedIntegral A B (orderedApprox A B k) t) = _
      rw [show flow (A+B) t = flow A t + orderedIntegral A B (flow (A+B)) t from duhamel A B t,
        add_sub_add_left_eq_sub, orderedIntegral_sub _ _ (continuous_flow _) (continuous_orderedApprox ..)]
    rw [heq]
    let f (s : ℝ) := flow A (t-s) * B * E s
    have hf : Continuous f := (((continuous_flow _).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul hE
    have hpt (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) :
        ‖f s‖ ≤ (‖Z‖^(k+1) / k.factorial) * s^k := by
      have hAB := (norm_mul_le (flow A (t-s)) B).trans
        (mul_le_mul_of_nonneg_right (hheat (t-s) (sub_nonneg.mpr hs.2)) (norm_nonneg _))
      rw [one_mul, hB] at hAB
      exact ((norm_mul_le ..).trans (mul_le_mul hAB (ih hs.1) (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by rw [pow_succ]; ring)
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, ‖f s‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, (‖Z‖^(k+1) / k.factorial) * s^k :=
        intervalIntegral.integral_mono_on ht (hf.norm.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _) hpt
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
        push_cast
        rw [zero_pow (by omega : k+1 ≠ 0), sub_zero]
        rw [mul_comm ((k : ℝ) + 1), div_mul_eq_div_div]
        ring

private theorem continuous_orderedApprox_param {d : ℕ} (A : Mat d) (k : ℕ) :
    Continuous (fun x : Mat d × ℝ ↦ orderedApprox A x.1 k x.2) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    apply ((continuous_flow A).comp continuous_snd).add
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (s := Prod.snd) _ continuous_snd
    change Continuous fun x : (Mat d × ℝ) × ℝ ↦
      flow A (x.1.2 - x.2) * x.1.1 * orderedApprox A x.1.1 k x.2
    exact (((continuous_flow A).comp (continuous_fst.snd.sub continuous_snd)).mul
      continuous_fst.fst).mul (ih.comp (continuous_fst.fst.prodMk continuous_snd))

/-- The ordered integral expansion converges for arbitrary positive drift. -/
theorem orderedApprox_tendsto {d : ℕ} {L Z : Mat d} (hL : 0 ≤ L) (hZ : IsSelfAdjoint Z)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k ↦ orderedApprox (-L) (Complex.I • Z) k t) atTop
      (𝓝 (NormedSpace.exp (t • (-L + Complex.I • Z)))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (Real.summable_pow_div_factorial (‖Z‖ * t)).tendsto_atTop_zero
  rw [norm_sub_rev, mul_pow]
  exact orderedApprox_error hL hZ k ht

/-- Averaging the ordered integrals over the product Gaussian law gives the
comparison operator for every positive drift, without a bound on its norm. -/
theorem dampedGaussian_ordered_limit {n d : ℕ} {L : Mat d} (hL : 0 ≤ L)
    {X : Fin n → Mat d} (hX : ∀ i, IsSelfAdjoint (X i)) :
    Tendsto (fun k ↦ ∫ g, orderedApprox (-L) (Complex.I • gaussianSeries X g) k 1 ∂gaussianLaw n)
      atTop (𝓝 (dampedGaussian L X)) := by
  let F (k : ℕ) (g : Fin n → ℝ) := orderedApprox (-L) (Complex.I • gaussianSeries X g) k 1
  let U (g : Fin n → ℝ) := NormedSpace.exp (-L + Complex.I • gaussianSeries X g)
  have hcont : Continuous (gaussianSeries X) := by unfold gaussianSeries; fun_prop
  apply tendsto_integral_of_dominated_convergence
    (F := F) (f := U) (fun g ↦ 1 + Real.exp ‖gaussianSeries X g‖)
  · intro k
    exact ((continuous_orderedApprox_param (-L) k).comp
      ((hcont.const_smul Complex.I).prodMk continuous_const)).aestronglyMeasurable
  · exact (integrable_const 1).add (gaussian_exp_norm_integrable X)
  · intro k
    filter_upwards with g
    let Z := gaussianSeries X g
    have hz := gaussianSeries_selfAdjoint hX g
    have herr : ‖U g - F k g‖ ≤ ‖Z‖^k / k.factorial := by
      simpa only [U, F, one_smul, one_pow, mul_one] using
        (orderedApprox_error hL hz k (t := 1) zero_le_one)
    have hexp : ‖Z‖^k / k.factorial ≤ Real.exp ‖Z‖ :=
      (Finset.single_le_sum (f := fun j ↦ ‖Z‖ ^ j / j.factorial) (fun j _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (Real.sum_le_exp_of_nonneg (norm_nonneg _) _)
    calc
      ‖F k g‖ ≤ ‖U g‖ + ‖U g - F k g‖ := by
        simpa only [norm_sub_rev (F k g) (U g)] using norm_le_norm_add_norm_sub' (F k g) (U g)
      _ ≤ _ := add_le_add (norm_damped_exp_le hL hz) (herr.trans hexp)
  · filter_upwards with g
    simpa only [F, U, one_smul] using
      (orderedApprox_tendsto hL (gaussianSeries_selfAdjoint hX g) (t := 1) zero_le_one)

end
end SquareRootBoundary.FullPass
