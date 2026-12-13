module

public import FullPassUndamped
public import FullPassMultiplicity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The Gaussian coefficients of the matrix exponential -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open MeasureTheory Filter
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

theorem gaussianSeries_pow_words {n d : ℕ} (X : Fin n → Mat d) (g : Fin n → ℝ) (k : ℕ) :
    gaussianSeries X g ^ k = ∑ f : Fin k → Fin n,
      gaussianWord (List.ofFn f) g • (List.ofFn (fun j ↦ X (f j))).prod := by
  induction k with
  | zero => simp [gaussianWord]
  | succ k ih =>
    rw [pow_succ', ih, gaussianSeries, Finset.sum_mul,
      ← (Fin.consEquiv (fun _ : Fin (k+1) ↦ Fin n)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    change _ = gaussianWord (List.ofFn (Fin.cons i f)) g • _
    rw [List.ofFn_cons]
    simp [gaussianWord, List.ofFn_succ, smul_smul, Function.comp_def, mul_comm (g i)]

/-- A single scalar coefficient for the exponential of an imaginary Gaussian series. -/
def gaussianCoeff {n : ℕ} (c : Fin n → ℕ) : ℂ :=
  ∏ i, Complex.I ^ c i * (gaussianMoment (c i) : ℂ)

theorem gaussianCoeff_word {n k : ℕ} (f : Fin k → Fin n) :
    gaussianCoeff (occupancy f) = Complex.I ^ k * (wordMoment (List.ofFn f) : ℂ) := by
  rw [gaussianCoeff, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, occupancy_sum,
    wordMoment_factorizes, Complex.ofReal_prod]
  simp only [occupancy_count]

def gaussianTerm {n d : ℕ} (X : Fin n → Mat d) (k : ℕ) : Mat d :=
  (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → Fin n,
    gaussianCoeff (occupancy f) • (List.ofFn (fun j ↦ X (f j))).prod

private theorem gaussianTerm_eq_integral {n d : ℕ} (X : Fin n → Mat d) (k : ℕ) :
    gaussianTerm X k = ∫ g, (k.factorial : ℝ)⁻¹ •
      (Complex.I • gaussianSeries X g) ^ k ∂gaussianLaw n := by
  have hf (f : Fin k → Fin n) := (gaussianWord_integrable (List.ofFn f)).smul_const
    (List.ofFn (fun j ↦ X (f j))).prod
  simp_rw [integral_smul, smul_pow, integral_smul, gaussianSeries_pow_words X _ k]
  rw [integral_finsetSum _ fun f _ ↦ hf f, Finset.smul_sum]
  unfold gaussianTerm
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [gaussianCoeff_word, integral_smul_const, ← wordMoment]
  rw [mul_smul, Complex.coe_smul]

private theorem exp_abs_integrable (a : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (a * |t|)) standardGaussian := by
  have h := (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a).add
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-a))
  apply h.mono' (by fun_prop)
  filter_upwards with t
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge ht), mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- The norm of every finite matrix Gaussian series has a finite exponential moment. -/
theorem gaussian_exp_norm_integrable {n d : ℕ} (X : Fin n → Mat d) :
    Integrable (fun g ↦ Real.exp ‖gaussianSeries X g‖) (gaussianLaw n) := by
  have h := Integrable.fintype_prod (fun i ↦ exp_abs_integrable ‖X i‖)
  apply h.mono' (Continuous.aestronglyMeasurable (by unfold gaussianSeries; fun_prop))
  filter_upwards with g
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hg : ‖gaussianSeries X g‖ ≤ ∑ i, ‖X i‖ * |g i| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_comm])
  exact (Real.exp_le_exp.mpr hg).trans_eq (Real.exp_sum _ _)

/-- Taylor expansion under the actual product Gaussian law, in operator norm. -/
theorem gaussianTerm_tendsto {n d : ℕ} [Nonempty (Fin d)] (X : Fin n → Mat d) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, gaussianTerm X k) atTop
      (𝓝 (dampedGaussian 0 X)) := by
  let A (g : Fin n → ℝ) := Complex.I • gaussianSeries X g
  let term (k : ℕ) (g : Fin n → ℝ) := (k.factorial : ℝ)⁻¹ • (A g) ^ k
  let bound (g : Fin n → ℝ) := Real.exp ‖A g‖
  have intb : Integrable bound (gaussianLaw n) := by
    simpa only [bound, A, norm_smul, Complex.norm_I, one_mul] using gaussian_exp_norm_integrable X
  have hterm (k : ℕ) (g : Fin n → ℝ) : ‖term k g‖ ≤ ‖A g‖ ^ k / k.factorial := by
    dsimp only [term]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le _ k) (by positivity)
  have hint (k : ℕ) : Integrable (term k) (gaussianLaw n) := by
    apply intb.mono' (Continuous.aestronglyMeasurable (by dsimp only [term, A, gaussianSeries]; fun_prop))
    filter_upwards with g
    exact (hterm k g).trans ((Finset.single_le_sum (f := fun j ↦ ‖A g‖ ^ j / j.factorial)
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg (norm_nonneg _) (k+1)))
  have hbound (N : ℕ) (g : Fin n → ℝ) : ‖∑ k ∈ Finset.range N, term k g‖ ≤ bound g := calc
    _ ≤ ∑ k ∈ Finset.range N, ‖term k g‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ‖A g‖ ^ k / k.factorial := Finset.sum_le_sum fun k _ ↦ hterm k g
    _ ≤ _ := Real.sum_le_exp_of_nonneg (norm_nonneg _) _
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun N g ↦ ∑ k ∈ Finset.range N, term k g) (μ := gaussianLaw n) bound
    (fun N ↦ (integrable_finsetSum _ fun k _ ↦ hint k).aestronglyMeasurable) intb
    (fun N ↦ Eventually.of_forall (hbound N))
    (Eventually.of_forall fun g ↦ (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (A g)).tendsto_sum_nat)
  simpa only [integral_finsetSum _ fun k _ ↦ hint k, gaussianTerm_eq_integral, dampedGaussian,
    neg_zero, zero_add, term, A] using hlim

end
end SquareRootBoundary.FullPass
