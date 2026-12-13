module

public import LearningRate
public import Mathlib.Analysis.Matrix.Spectrum

/-! # The compressed covariance below the full-pass threshold -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
open Filter
noncomputable section

theorem sum_eq_smul_mean {n d : ℕ} (hn : 0 < n) (A : Fin n → Mat d) :
    ∑ i, A i = (n : ℝ) • mean A := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [mean, smul_smul, hn']

/-- Operator variance of positive contractions about their arithmetic mean. -/
theorem centered_variance_le {n d : ℕ} (hn : 0 < n) {M : Fin n → Mat d}
    (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    ∑ i, (M i - mean M) ^ 2 ≤ ((n : ℝ) / 4) • (1 : Mat d) := by
  let H := mean M
  have hsq (i) : M i ^ 2 ≤ M i := by
    simpa only [pow_one] using CStarAlgebra.pow_antitone (h1 i) (h0 i) (by decide : 1 ≤ 2)
  have hh : IsSelfAdjoint H := .of_nonneg (mean_nonneg h0)
  have hc : IsSelfAdjoint ((1 / 2 : ℝ) • (1 : Mat d)) :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) (.one _)
  have hid : (H - (1 / 2 : ℝ) • 1) ^ 2 = (1 / 4 : ℝ) • 1 - (H - H ^ 2) := by
    simp only [pow_two, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
    module
  have hvar := (hh.sub hc).sq_nonneg
  rw [hid, sub_nonneg] at hvar
  rw [sum_centered_sq hn]
  calc
    _ ≤ (∑ i, M i) - (n : ℝ) • H ^ 2 :=
      sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ hsq i) _
    _ = (n : ℝ) • (H - H ^ 2) := by rw [sum_eq_smul_mean hn M, smul_sub]
    _ ≤ (n : ℝ) • ((1 / 4 : ℝ) • (1 : Mat d)) :=
      smul_le_smul_of_nonneg_left hvar (Nat.cast_nonneg _)
    _ = _ := by rw [smul_smul]; congr 1; ring

/-- Compression decreases the square of a Hermitian matrix in the Loewner order. -/
theorem compressed_square_le {d : ℕ} {P D : Mat d} (hP : IsStarProjection P)
    (hD : IsSelfAdjoint D) : (P * D * P) ^ 2 ≤ P * D ^ 2 * P := by
  have hp : P ≤ 1 := hP.le_one
  have hi := IsSelfAdjoint.conjugate_le_conjugate
    (IsSelfAdjoint.conjugate_le_conjugate hp hD) hP.isSelfAdjoint
  simpa only [pow_two, mul_assoc, ← mul_assoc P P, hP.isIdempotentElem.eq, mul_one] using hi

/-- Covariance of the compressed normalized updates. The hypothesis concerns only the
square of their total compressed drift. -/
theorem compressed_variance_le {n d : ℕ} (hn : 0 < n) {M : Fin n → Mat d}
    (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) {P : Mat d} (hP : IsStarProjection P)
    (γ μ : ℝ) (hL : (∑ i, P * (γ • (μ • 1 - M i)) * P) ^ 2 ≤ P) :
    ∑ i, (P * (γ • (μ • 1 - M i)) * P) ^ 2 ≤
      ((n : ℝ) * γ ^ 2 / 4 + (n : ℝ)⁻¹) • P := by
  let Y (i : Fin n) := P * (γ • (μ • 1 - M i)) * P
  let D (i : Fin n) := M i - mean M
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hsum : (∑ i, Y i) = (n : ℝ) • (P * (γ • (μ • 1 - mean M)) * P) := by
    simp only [Y, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.smul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, sum_eq_smul_mean hn M]
    rw [smul_comm μ, ← smul_sub, smul_comm γ, mul_smul_comm, smul_mul_assoc]
  have hmean : mean Y = P * (γ • (μ • 1 - mean M)) * P := by
    rw [mean, hsum, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have hdiff (i) : (Y i - mean Y) ^ 2 = γ ^ 2 • (P * D i * P) ^ 2 := by
    rw [hmean]
    change (P * (γ • (μ • 1 - M i)) * P - P * (γ • (μ • 1 - mean M)) * P) ^ 2 = _
    rw [← sub_mul, ← mul_sub, ← smul_sub, sub_sub_sub_cancel_left, ← neg_sub (M i),
      smul_neg, mul_neg, neg_mul, neg_sq, mul_smul_comm, smul_mul_assoc, smul_pow]
  have hc : ∑ i, (P * D i * P) ^ 2 ≤ ((n : ℝ) / 4) • P := by
    calc
      _ ≤ ∑ i, P * (D i ^ 2) * P := Finset.sum_le_sum fun i _ ↦ compressed_square_le hP
        ((IsSelfAdjoint.of_nonneg (h0 i)).sub (IsSelfAdjoint.of_nonneg (mean_nonneg h0)))
      _ = P * (∑ i, D i ^ 2) * P := by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ P * (((n : ℝ) / 4) • 1) * P :=
        IsSelfAdjoint.conjugate_le_conjugate (centered_variance_le hn h0 h1) hP.isSelfAdjoint
      _ = _ := by rw [mul_smul_comm, mul_one, smul_mul_assoc, hP.isIdempotentElem.eq]
  have hshift : (n : ℝ) • mean Y ^ 2 ≤ (n : ℝ)⁻¹ • P := by
    have hl := smul_le_smul_of_nonneg_left hL (by positivity : 0 ≤ (n : ℝ)⁻¹)
    change (n : ℝ)⁻¹ • (∑ i, Y i) ^ 2 ≤ _ at hl
    rw [sum_eq_smul_mean hn Y, smul_pow, smul_smul] at hl
    convert hl using 2
    field_simp
  change ∑ i, Y i ^ 2 ≤ _
  calc
    _ = (∑ i, (Y i - mean Y) ^ 2) + (n : ℝ) • mean Y ^ 2 := by
      rw [sum_centered_sq hn, sub_add_cancel]
    _ = γ ^ 2 • (∑ i, (P * D i * P) ^ 2) + (n : ℝ) • mean Y ^ 2 := by
      simp only [hdiff, Finset.smul_sum]
    _ ≤ γ ^ 2 • (((n : ℝ) / 4) • P) + (n : ℝ)⁻¹ • P :=
      add_le_add (smul_le_smul_of_nonneg_left hc (sq_nonneg γ)) hshift
    _ = _ := by rw [smul_smul, ← add_smul]; congr 1; ring

/-- The spectral projection of the drift on the interval from zero through one. -/
def lowProjection {d : ℕ} (L : Mat d) : Mat d :=
  cfc (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then (1 : ℝ) else 0) L

theorem lowProjection_spec {d : ℕ} {L : Mat d} (hL : IsSelfAdjoint L) :
    IsStarProjection (lowProjection L) ∧ Commute (lowProjection L) L ∧
      (lowProjection L * L * lowProjection L) ^ 2 ≤ lowProjection L := by
  let χ (x : ℝ) : ℝ := if x ∈ Set.Icc (0 : ℝ) 1 then 1 else 0
  have cont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ L) := L.finite_real_spectrum.continuousOn f
  change IsStarProjection (cfc χ L) ∧ Commute (cfc χ L) L ∧ (cfc χ L * L * cfc χ L) ^ 2 ≤ cfc χ L
  have hi : cfc χ L * cfc χ L = cfc χ L := by
    rw [← cfc_mul χ χ L (cont _) (cont _)]
    apply cfc_congr
    intro x _
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp only [χ, hx, ite_true, ite_false, zero_mul, one_mul]
  have hcomm := cfc_commute_cfc χ (id : ℝ → ℝ) L
  rw [cfc_id ℝ L hL] at hcomm
  refine ⟨⟨hi, IsSelfAdjoint.cfc⟩, hcomm, ?_⟩
  have hcomp : cfc χ L * L * cfc χ L = cfc (fun x ↦ χ x * x * χ x) L := by
    rw [cfc_mul (fun x ↦ χ x * x) χ L (cont _) (cont _)]
    congr 1
    have h := (cfc_mul χ id L (cont _) (cont _)).symm
    rw [cfc_id ℝ L hL] at h
    exact h
  rw [hcomp, ← cfc_pow _ 2 L (cont _)]
  apply cfc_mono _ (cont _) (cont _)
  intro x _
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · simp only [χ, hx, ite_true, one_mul, mul_one]
    exact pow_le_one₀ hx.1 hx.2
  · simp only [χ, hx, ite_false, zero_mul, zero_pow (by decide : 2 ≠ 0), le_refl]

/-- The factor \(1/4\) persists after cutting off the actual total drift of the updates. -/
theorem low_covariance_le {n d : ℕ} (hn : 0 < n) {M : Fin n → Mat d}
    (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) (γ μ : ℝ) :
    let X := fun i ↦ γ • (μ • (1 : Mat d) - M i)
    let L := -∑ i, X i
    let P := lowProjection L
    ∑ i, (P * X i * P) ^ 2 ≤ ((n : ℝ) * γ ^ 2 / 4 + (n : ℝ)⁻¹) • P := by
  intro X L P
  have hx (i) : IsSelfAdjoint (X i) := IsSelfAdjoint.smul (IsSelfAdjoint.all γ)
    ((IsSelfAdjoint.smul (IsSelfAdjoint.all μ) (.one _)).sub (.of_nonneg (h0 i)))
  have hl : IsSelfAdjoint L := by
    change star (-∑ i, X i) = _
    simp only [star_neg, star_sum, fun i ↦ (hx i).star_eq]
    rfl
  obtain ⟨hp, _, h⟩ := lowProjection_spec hl
  apply compressed_variance_le hn h0 h1 hp
  change (∑ i, P * X i * P) ^ 2 ≤ P
  change (P * (-(∑ i, X i)) * P) ^ 2 ≤ P at h
  simpa only [mul_neg, neg_mul, neg_sq, Finset.mul_sum, Finset.sum_mul] using h

/-- Uniform budgets at all steps up to c/√n. The strict inequality q < π² is the
place where the sharp leading constant enters the lower-bound argument. -/
theorem subcritical_budgets {c : ℝ} (hc : 0 < c) (hcπ : c < 2 * Real.pi) :
    ∃ q ∈ Set.Ioo (0 : ℝ) (Real.pi ^ 2), ∃ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ η ∈ Set.Icc (0 : ℝ) (c / Real.sqrt n), ∀ ρ : ℝ, 1 - η ≤ ρ →
        0 < ρ ∧ η / ρ ≤ ε ∧ n * (η / ρ) ^ 2 ≤ C ∧
        n * (η / ρ) ^ 2 / 4 + (n : ℝ)⁻¹ ≤ q := by
  obtain ⟨a, hca, haπ⟩ := exists_between hcπ
  have ha : 0 < a := hc.trans hca
  have hgap : a ^ 2 / 4 < Real.pi ^ 2 := by
    nlinarith [sq_lt_sq' (by linarith [Real.pi_pos] : -(2 * Real.pi) < a) haπ]
  obtain ⟨q, haq, hq⟩ := exists_between hgap
  refine ⟨q, ⟨lt_trans (by positivity : 0 < a ^ 2 / 4) haq, hq⟩, a ^ 2, sq_pos_of_pos ha, ?_⟩
  intro ε hε
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have step0 : Tendsto (fun n : ℕ ↦ c / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using
      (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp hs)
  have invn : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have small : 0 < 1 - c / a := sub_pos.mpr ((div_lt_one ha).2 hca)
  have scaled : Tendsto (fun n : ℕ ↦ a / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using
      (tendsto_const_nhds (x := a)).mul (tendsto_inv_atTop_zero.comp hs)
  filter_upwards [eventually_ge_atTop 1, step0.eventually_lt_const small,
    scaled.eventually_lt_const hε, invn.eventually_lt_const (sub_pos.mpr haq)] with n hn hh he hi
  intro η hη ρ hρ
  have hs' : 0 < Real.sqrt (n : ℝ) := by positivity
  have hra : c / a ≤ ρ := by linarith [hη.2]
  have hr : 0 < ρ := (div_pos hc ha).trans_le hra
  have hratio : η / ρ ≤ a / Real.sqrt n := by
    apply (div_le_iff₀ hr).mpr
    rw [div_mul_eq_mul_div, le_div_iff₀ hs']
    exact ((le_div_iff₀ hs').mp hη.2).trans (by simpa only [mul_comm] using (div_le_iff₀ ha).mp hra)
  have hsquare := pow_le_pow_left₀ (div_nonneg hη.1 hr.le) hratio 2
  rw [div_pow a, Real.sq_sqrt (Nat.cast_nonneg n), le_div_iff₀ (by positivity)] at hsquare
  exact ⟨hr, hratio.trans he.le, by linarith, by linarith⟩

end
end SquareRootBoundary.FullPass
