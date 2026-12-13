module

public import QuadraticEnergy

/-! # Learning-rate normalization for the sufficient comparison

The matrices below are the normalized mean and the centered increments from (14).
-/

@[expose] public section
namespace SquareRootBoundary.Energy
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- The largest eigenvalue of the positive arithmetic mean of the updates. -/
def scale {n d : ℕ} (η : ℝ) (M : Fin n → Mat d) := ‖mean (step η M)‖

def normalizedMean {n d : ℕ} (η : ℝ) (M : Fin n → Mat d) : Mat d :=
  (scale η M)⁻¹ • mean (step η M)

def centered {n d : ℕ} (η : ℝ) (M : Fin n → Mat d) (i : Fin n) : Mat d :=
  (scale η M)⁻¹ • (step η M i - mean (step η M))

theorem normalized_step {n d : ℕ} (η : ℝ) (M : Fin n → Mat d) (i : Fin n) :
    normalizedMean η M + centered η M i = (scale η M)⁻¹ • step η M i := by
  rw [normalizedMean, centered, ← smul_add]; congr 1; abel

theorem centered_sum {n d : ℕ} (hn : 0 < n) (η : ℝ) (M : Fin n → Mat d) :
    ∑ i, centered η M i = 0 := by
  have hnr : (n : ℝ) ≠ 0 := by positivity
  simp only [centered, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, mean, smul_smul,
    inv_mul_cancel₀ hnr, one_smul, sub_self, smul_zero]

theorem scale_lower {n d : ℕ} [Nonempty (Fin d)] (hn : 0 < n)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1) {M : Fin n → Mat d} (hM : ∀ i, M i ≤ 1) :
    1 - η ≤ scale η M := by
  have h : (1 - η) • (1 : Mat d) ≤ mean (step η M) := by
    rw [sub_smul, one_smul, mean_step hn]
    exact sub_le_sub_left (smul_le_smul_of_nonneg_left (mean_le_one hn hM) hη) _
  have hh := CStarAlgebra.norm_le_norm_of_le_of_nonneg h
    (smul_nonneg (sub_nonneg.mpr hη'.le) zero_le_one)
  simpa [scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hη'.le)] using hh

theorem normalization_bounds {n d : ℕ} [Nonempty (Fin d)] (hn : 0 < n)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1) {M : Fin n → Mat d}
    (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    0 ≤ normalizedMean η M ∧ normalizedMean η M ≤ 1 ∧
    (∀ i, IsSelfAdjoint (centered η M i)) ∧
    (∀ i, ‖centered η M i‖ ≤ η / (1 - η)) := by
  let ρ := scale η M
  have hρ := scale_lower hn hη hη' h1
  have hp : 0 < ρ := lt_of_lt_of_le (sub_pos.mpr hη') hρ
  have hA := steps_nonneg hη hη'.le h1
  have hG := mean_nonneg hA
  have hGsa := IsSelfAdjoint.of_nonneg hG
  have hgle := hGsa.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hgle
  refine ⟨smul_nonneg (inv_nonneg.mpr hp.le) hG, ?_, ?_, ?_⟩
  · have hl := smul_le_smul_of_nonneg_left hgle (inv_nonneg.mpr hp.le)
    change normalizedMean η M ≤ ρ⁻¹ • (ρ • 1) at hl
    simpa only [smul_smul, inv_mul_cancel₀ hp.ne', one_smul] using hl
  · intro i
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) ((IsSelfAdjoint.of_nonneg (hA i)).sub hGsa)
  · intro i
    have hd : mean (step η M) = 1 - η • mean M := mean_step hn η M
    have heq : step η M i - mean (step η M) = η • (mean M - M i) := by
      rw [step, hd, smul_sub]; abel
    have hH := mean_nonneg h0
    have hH' := mean_le_one hn h1
    have hbound : ‖mean M - M i‖ ≤ 1 := by
      apply norm_le_of_order ((IsSelfAdjoint.of_nonneg hH).sub (IsSelfAdjoint.of_nonneg (h0 i))) zero_le_one
      · simpa only [one_smul, zero_sub] using sub_le_sub hH (h1 i)
      · simpa only [one_smul, sub_zero] using sub_le_sub hH' (h0 i)
    rw [centered, heq, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) hη)]
    calc
      _ ≤ ρ⁻¹ * η * 1 := mul_le_mul_of_nonneg_left hbound (mul_nonneg (inv_nonneg.mpr hp.le) hη)
      _ = η / ρ := by ring
      _ ≤ _ := div_le_div_of_nonneg_left hη (sub_pos.mpr hη') hρ

/-- The manuscript step implies exactly the small parameter in (17). -/
theorem rate_budget {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η)
    (hstep : η ≤ Real.sqrt n / (3 * m + Real.sqrt n)) :
    η < 1 ∧ (m : ℝ) ^ 2 * (η / (1 - η)) ^ 2 / n ≤ 1 / 9 := by
  have hs : 0 < Real.sqrt (n : ℝ) := by positivity
  have hd : (0 : ℝ) < 3 * m + Real.sqrt n := by positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hη' : η < 1 := hstep.trans_lt ((div_lt_one hd).mpr (by linarith))
  have hr := (le_div_iff₀ hd).mp hstep
  have h0 : 0 ≤ (m : ℝ) * (η / (1 - η)) := mul_nonneg hm'.le (div_nonneg hη (sub_nonneg.mpr hη'.le))
  have hh : (m : ℝ) * (η / (1 - η)) ≤ Real.sqrt n / 3 := by
    rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hη')]
    nlinarith
  have hh2 := pow_le_pow_left₀ h0 hh 2
  refine ⟨hη', (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr ?_⟩
  rw [mul_pow, div_pow (Real.sqrt n) 3, Real.sq_sqrt (Nat.cast_nonneg n)] at hh2
  linarith

/-- With the finite relative remainder bound, the normalized order estimate rescales
to the original PSD contractions and the original learning rate of Theorem 1.1. -/
theorem sampling_of_remainder {m n d : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {η : ℝ} (hη : 0 ≤ η) (hstep : η ≤ Real.sqrt n / (3 * m + Real.sqrt n))
    {M : Fin n → Mat d} (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1)
    (hrem :
      let B := normalizedMean η M
      let X := centered η M
      let J := energy m B X
      let R := shuffled m (fun i ↦ B + X i) - B ^ m + quadratic m B X
      (-J ≤ R ∧ R ≤ J)) :
    let A := step η M
    let ρ := ‖mean A‖
    (-((ρ ^ m / 9) • (1 : Mat d)) ≤ shuffled m A ∧
      shuffled m A ≤ ρ ^ m • 1 ∧ ‖shuffled m A‖ ≤ ρ ^ m) := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl hd =>
    simp [Subsingleton.elim (shuffled m (step η M)) 0,
      Subsingleton.elim (1 : Mat d) 0, pow_nonneg (norm_nonneg _) m]
  | inr hd =>
    have hn : 0 < n := by omega
    have ⟨hη', hΘ⟩ := rate_budget (by omega : 0 < m) hn hη hstep
    obtain ⟨hb, hb', hx, hδ⟩ := normalization_bounds hn hη hη' h0 h1
    obtain ⟨hl, hu, hnorm⟩ := comparison_of_remainder hm hmn hb hb' hx hδ hΘ hrem
    let ρ := scale η M
    have hp : 0 < ρ := (sub_pos.mpr hη').trans_le (scale_lower hn hη hη' h1)
    have hscale : ρ ^ m • shuffled m (fun i ↦ normalizedMean η M + centered η M i) =
        shuffled m (step η M) := by
      simp_rw [normalized_step]
      rw [shuffled_smul, smul_smul]
      change (ρ ^ m * (ρ⁻¹) ^ m) • _ = _
      rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_smul]
    change -((ρ ^ m / 9) • (1 : Mat d)) ≤ shuffled m (step η M) ∧
      shuffled m (step η M) ≤ ρ ^ m • 1 ∧ ‖shuffled m (step η M)‖ ≤ ρ ^ m
    have hll := smul_le_smul_of_nonneg_left hl (pow_nonneg hp.le m)
    have huu := smul_le_smul_of_nonneg_left hu (pow_nonneg hp.le m)
    rw [hscale, smul_neg, smul_smul] at hll
    rw [hscale] at huu
    refine ⟨by simpa only [mul_one_div] using hll, huu, ?_⟩
    rw [← hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp.le _)]
    simpa using mul_le_mul_of_nonneg_left hnorm (pow_nonneg hp.le m)

end
end SquareRootBoundary.Energy
