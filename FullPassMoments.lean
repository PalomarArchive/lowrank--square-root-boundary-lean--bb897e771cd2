module

public import FullPassGaussian
public import FullPassCosine
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! # The second and fourth moments of a Hermitian Gaussian series -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open MeasureTheory
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

def gaussianSeries {n d : ℕ} (Y : Fin n → Mat d) (x : Fin n → ℝ) : Mat d := ∑ i, x i • Y i

private def matrixMoment {n d : ℕ} (Y : Fin n → Mat d) : ℕ → List (Fin n) → Mat d
  | 0, l => wordMoment l • 1
  | k + 1, l => ∑ i, Y i * matrixMoment Y k (i :: l)

private theorem integral_weighted_pow {n d : ℕ} (Y : Fin n → Mat d) (k : ℕ) (l : List (Fin n)) :
    Integrable (fun x ↦ gaussianWord l x • gaussianSeries Y x ^ k) (gaussianLaw n) ∧
      (∫ x, gaussianWord l x • gaussianSeries Y x ^ k ∂gaussianLaw n) = matrixMoment Y k l := by
  induction k generalizing l with
  | zero =>
    simp only [pow_zero, matrixMoment, integral_smul_const, wordMoment]
    exact ⟨(gaussianWord_integrable l).smul_const _, trivial⟩
  | succ k ih =>
    let F (i : Fin n) (x : Fin n → ℝ) := gaussianWord (i :: l) x • gaussianSeries Y x ^ k
    have hi (i) : Integrable (F i) (gaussianLaw n) := (ih (i :: l)).1
    have hmul (i) : Integrable (fun x ↦ Y i * F i x) (gaussianLaw n) :=
      ((ContinuousLinearMap.mul ℝ (Mat d) (Y i)).integrable_comp (hi i))
    have h (x) : gaussianWord l x • gaussianSeries Y x ^ (k + 1) = ∑ i, Y i * F i x := by
      rw [pow_succ', gaussianSeries, Finset.sum_mul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ = Y i * ((x i * gaussianWord l x) • gaussianSeries Y x ^ k)
      rw [smul_mul_assoc, smul_smul, mul_smul_comm, mul_comm (x i)]
      rfl
    simp_rw [h]
    refine ⟨integrable_finsetSum _ fun i _ ↦ hmul i, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ hmul i]
    apply Finset.sum_congr rfl
    intro i _
    change (∫ x, (ContinuousLinearMap.mul ℝ (Mat d) (Y i)) (F i x) ∂gaussianLaw n) = _
    rw [ContinuousLinearMap.integral_comp_comm _ (hi i)]
    exact congrArg (Y i * ·) (ih (i :: l)).2

theorem gaussianSeries_integrable_pow {n d : ℕ} (Y : Fin n → Mat d) (k : ℕ) :
    Integrable (fun x ↦ gaussianSeries Y x ^ k) (gaussianLaw n) := by
  simpa only [gaussianWord, List.map_nil, List.prod_nil, one_smul]
    using (integral_weighted_pow Y k []).1

/-- The covariance is the sum of squares even when the coefficients do not commute. -/
theorem integral_gaussianSeries_sq {n d : ℕ} (Y : Fin n → Mat d) :
    (∫ x, gaussianSeries Y x ^ 2 ∂gaussianLaw n) = ∑ i, Y i ^ 2 := by
  have h := (integral_weighted_pow Y 2 []).2
  simp only [gaussianWord, List.map_nil, List.prod_nil, one_smul] at h
  rw [h]
  simp [matrixMoment, wick_two, ite_smul, mul_ite, pow_two]

/-- The three Wick contractions with their original matrix ordering. -/
theorem integral_gaussianSeries_four {n d : ℕ} (Y : Fin n → Mat d) :
    let Q := ∑ i, Y i ^ 2
    (∫ x, gaussianSeries Y x ^ 4 ∂gaussianLaw n) =
      Q ^ 2 + (∑ i, Y i * Q * Y i) + ∑ i, ∑ j, Y i * Y j * Y i * Y j := by
  intro Q
  have h := (integral_weighted_pow Y 4 []).2
  simp only [gaussianWord, List.map_nil, List.prod_nil, one_smul] at h
  rw [h]
  simp only [matrixMoment, wick_four, add_smul, mul_add, Finset.sum_add_distrib,
    ite_smul, one_smul, zero_smul, mul_ite, mul_zero, mul_one, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  simp only [Q, pow_two, Finset.sum_mul, Finset.mul_sum, mul_assoc, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun i j ↦ Y j * (Y j * (Y i * Y i)))]
  abel

theorem gaussianSeries_selfAdjoint {n d : ℕ} {Y : Fin n → Mat d}
    (hY : ∀ i, IsSelfAdjoint (Y i)) (g : Fin n → ℝ) : IsSelfAdjoint (gaussianSeries Y g) := by
  change star (∑ i, g i • Y i) = _
  simp only [star_sum, star_smul, star_trivial, fun i ↦ (hY i).star_eq]
  rfl

theorem integrable_cos_gaussianSeries {n d : ℕ} {Y : Fin n → Mat d}
    (hY : ∀ i, IsSelfAdjoint (Y i)) :
    Integrable (fun x ↦ cfc Real.cos (gaussianSeries Y x)) (gaussianLaw n) := by
  have hcont : Continuous (gaussianSeries Y) := by unfold gaussianSeries; fun_prop
  have hcos := hcont.cfc_of_mem_nhdsSet (s := Set.univ) Real.cos Filter.univ_mem
    (gaussianSeries_selfAdjoint hY) Real.continuous_cos.continuousOn
  apply Integrable.of_bound hcos.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  exact norm_cfc_le zero_le_one fun t _ ↦ Real.abs_cos_le_one t

private theorem lift_cos_quartic {d : ℕ} {m τ : ℝ}
    (h : ∀ x : ℝ, m * (x ^ 2 - τ * x ^ 4) ≤ 1 - Real.cos x)
    {A : Mat d} (ha : IsSelfAdjoint A) :
    m • (A ^ 2 - τ • A ^ 4) ≤ 1 - cfc Real.cos A := by
  have he := cfc_mono (a := A) (fun x _ ↦ h x)
  rw [cfc_const_mul m _ A, cfc_sub (· ^ 2) _ A, cfc_const_mul τ _ A,
    cfc_pow_id A 2 ha, cfc_pow_id A 4 ha, cfc_sub (fun _ : ℝ ↦ 1) Real.cos A,
    cfc_const (1 : ℝ) A ha, map_one] at he
  exact he

private theorem lift_cos_quadratic {d : ℕ} {k σ : ℝ}
    (h : ∀ x : ℝ, k * (1 - σ * x ^ 2) ≤ 1 + Real.cos x)
    {A : Mat d} (ha : IsSelfAdjoint A) :
    k • (1 - σ • A ^ 2) ≤ 1 + cfc Real.cos A := by
  have he := cfc_mono (a := A) (fun x _ ↦ h x)
  rw [cfc_const_mul k _ A, cfc_sub (fun _ : ℝ ↦ 1) _ A, cfc_const_mul σ _ A,
    cfc_pow_id A 2 ha, cfc_add A (fun _ : ℝ ↦ 1) Real.cos, cfc_const (1 : ℝ) A ha, map_one] at he
  exact he

/-- Uniform spectral gaps for the actual expected matrix cosine. The deficit at +1
controls the covariance in every direction. The deficit at −1 controls the identity. -/
theorem gaussian_cosine_gaps {q : ℝ} (hq : 0 ≤ q) (hqπ : q < Real.pi ^ 2) :
    ∃ k₁ > (0 : ℝ), ∃ k₂ > (0 : ℝ), ∀ {n d : ℕ} (Y : Fin n → Mat d),
      (∀ i, IsSelfAdjoint (Y i)) → (∑ i, Y i ^ 2) ≤ q • (1 : Mat d) →
      let G := ∫ x, cfc Real.cos (gaussianSeries Y x) ∂gaussianLaw n
      k₁ • (∑ i, Y i ^ 2) ≤ 1 - G ∧ k₂ • (1 : Mat d) ≤ 1 + G := by
  obtain ⟨s, hqs, hsπ⟩ := exists_between ((Real.sqrt_lt' Real.pi_pos).mpr hqπ)
  have hs : 0 < s := (Real.sqrt_nonneg _).trans_lt hqs
  have hs2 : q < s ^ 2 := (Real.sqrt_lt' hs).mp hqs
  let r := 2 * s
  have hr : 0 < r := by dsimp [r]; positivity
  have hrπ : r < 2 * Real.pi := by dsimp [r]; linarith
  have hr2 : 3 * q < r ^ 2 := by dsimp [r]; nlinarith [sq_nonneg s]
  obtain ⟨m, hm, hmX⟩ := cosine_quartic hr hrπ
  obtain ⟨ht, htX⟩ := cosine_quadratic hs hsπ
  let τ := (r ^ 2)⁻¹
  let σ := (s ^ 2)⁻¹
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hpos₁ : 0 < 1 - τ * (3 * q) := sub_pos.mpr ((inv_mul_lt_one₀ (sq_pos_of_pos hr)).mpr hr2)
  have hpos₂ : 0 < 1 - σ * q := sub_pos.mpr ((inv_mul_lt_one₀ (sq_pos_of_pos hs)).mpr hs2)
  refine ⟨m * (1 - τ * (3 * q)), mul_pos hm hpos₁,
    (1 + Real.cos s) * (1 - σ * q), mul_pos ht hpos₂, ?_⟩
  intro n d Y hY hQ G
  let Q := ∑ i, Y i ^ 2
  have h2 := gaussianSeries_integrable_pow Y 2
  have h4 := gaussianSeries_integrable_pow Y 4
  have hτi : Integrable (fun x ↦ τ • gaussianSeries Y x ^ 4) (gaussianLaw n) := h4.smul τ
  have hσi : Integrable (fun x ↦ σ • gaussianSeries Y x ^ 2) (gaussianLaw n) := h2.smul σ
  have hG := integrable_cos_gaussianSeries hY
  have hI : Integrable (fun _ : Fin n → ℝ ↦ (1 : Mat d)) (gaussianLaw n) := integrable_const _
  have h2eq := integral_gaussianSeries_sq Y
  have h4le : (∫ g, gaussianSeries Y g ^ 4 ∂gaussianLaw n) ≤ (3 * q) • Q := by
    rw [integral_gaussianSeries_four]
    exact fourth_pairing_le Y hY hQ
  constructor
  · have hi := integral_mono ((h2.sub (h4.smul τ)).smul m) (hI.sub hG)
      (fun x ↦ lift_cos_quartic hmX (gaussianSeries_selfAdjoint hY x))
    simp only [Pi.smul_apply, Pi.sub_apply, integral_smul, integral_sub h2 hτi,
      integral_sub hI hG, integral_const, probReal_univ, one_smul, h2eq] at hi
    apply le_trans _ hi
    change (m * (1 - τ * (3 * q))) • Q ≤ _
    rw [← smul_smul, sub_smul, one_smul, ← smul_smul]
    exact smul_le_smul_of_nonneg_left
      (sub_le_sub_left (smul_le_smul_of_nonneg_left h4le hτ) _) hm.le
  · have hi := integral_mono ((hI.sub (h2.smul σ)).smul (1 + Real.cos s)) (hI.add hG)
      (fun x ↦ lift_cos_quadratic htX (gaussianSeries_selfAdjoint hY x))
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, integral_smul, integral_sub hI hσi,
      integral_add hI hG, integral_const, probReal_univ, one_smul, h2eq] at hi
    apply le_trans _ hi
    rw [← smul_smul, sub_smul, one_smul, ← smul_smul]
    exact smul_le_smul_of_nonneg_left
      (sub_le_sub_left (smul_le_smul_of_nonneg_left hQ hσ) _) ht.le

end
end SquareRootBoundary.FullPass
