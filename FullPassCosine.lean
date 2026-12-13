module

public import CenteredComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Cosine bounds for the low spectral subspace -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open Real
noncomputable section

private theorem half_sinc_identity (x : ℝ) :
    (sinc (x / 2) ^ 2 / 2) * x ^ 2 = 1 - cos x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hid := cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hid
  rw [sinc_of_ne_zero (div_ne_zero hx (by norm_num)), hid]
  field_simp
  ring

/-- A quartic lower bound for the deficit at +1, valid on the entire real line. -/
theorem cosine_quartic {r : ℝ} (hr : 0 < r) (hπ : r < 2 * π) :
    ∃ m > (0 : ℝ), ∀ x : ℝ, m * (x ^ 2 - (r ^ 2)⁻¹ * x ^ 4) ≤ 1 - cos x := by
  let f (x : ℝ) := sinc (x / 2) ^ 2 / 2
  have hf : Continuous f := (continuous_sinc.comp (continuous_id.div_const 2)).pow 2 |>.div_const 2
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -r ≤ r)) hf.continuousOn
  have habs : |z / 2| < π := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(abs_le.mpr hz)]
  have hm : 0 < f z := div_pos (sq_pos_of_pos (sinc_pos habs)) (by norm_num)
  refine ⟨f z, hm, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ r
  · have hm' := hmin (abs_le.mp hx)
    calc
      _ ≤ f z * x ^ 2 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hm.le
      _ ≤ f x * x ^ 2 := mul_le_mul_of_nonneg_right hm' (sq_nonneg x)
      _ = _ := half_sinc_identity x
  · have hx' : r ^ 2 ≤ x ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hr.le (le_of_not_ge hx) 2
    have hs : 1 ≤ (r ^ 2)⁻¹ * x ^ 2 := (one_le_inv_mul₀ (sq_pos_of_pos hr)).2 hx'
    have hneg : x ^ 2 - (r ^ 2)⁻¹ * x ^ 4 ≤ 0 := by
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs)]
    exact (mul_nonpos_of_nonneg_of_nonpos hm.le hneg).trans (sub_nonneg.mpr (cos_le_one _))

/-- A quadratic lower bound for the deficit at −1, valid on the entire real line. -/
theorem cosine_quadratic {s : ℝ} (hs : 0 < s) (hsπ : s < π) :
    0 < 1 + cos s ∧ ∀ x : ℝ, (1 + cos s) * (1 - (s ^ 2)⁻¹ * x ^ 2) ≤ 1 + cos x := by
  have hcs := cos_lt_cos_of_nonneg_of_le_pi hs.le (le_refl π) hsπ
  rw [cos_pi] at hcs
  have hpos : 0 < 1 + cos s := by linarith
  refine ⟨hpos, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ s
  · have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hsπ.le hx
    rw [cos_abs] at h
    exact (mul_le_of_le_one_right hpos.le (sub_le_self _ (by positivity))).trans (by linarith)
  · have hx' : s ^ 2 ≤ x ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hs.le (le_of_not_ge hx) 2
    have h := (one_le_inv_mul₀ (sq_pos_of_pos hs)).2 hx'
    exact (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)).trans
      (by linarith [neg_one_le_cos x])

/-- The three contractions in the fourth Gaussian moment in matrix order. -/
theorem fourth_pairing_le {n d : ℕ} (Y : Fin n → Mat d) (hY : ∀ i, IsSelfAdjoint (Y i))
    {q : ℝ} (hQ : ∑ i, Y i ^ 2 ≤ q • (1 : Mat d)) :
    let Q := ∑ i, Y i ^ 2
    Q ^ 2 + (∑ i, Y i * Q * Y i) + (∑ i, ∑ j, Y i * Y j * Y i * Y j) ≤ (3 * q) • Q := by
  intro Q
  have h0 : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ (hY i).sq_nonneg
  have hQ2 : Q ^ 2 ≤ q • Q := by
    have hc : Commute Q (algebraMap ℝ (Mat d) q - Q) :=
      (Algebra.commute_algebraMap_right _ _).sub_right (Commute.refl _)
    rw [Algebra.algebraMap_eq_smul_one] at hc
    have hQ' : Q ≤ q • (1 : Mat d) := hQ
    have h := Commute.mul_nonneg h0 (sub_nonneg.mpr hQ') hc
    simpa only [mul_sub, mul_smul_comm, mul_one, ← pow_two, sub_nonneg] using h
  have hmid : (∑ i, Y i * Q * Y i) ≤ q • Q := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ IsSelfAdjoint.conjugate_le_conjugate hQ (hY i))
    simpa only [mul_smul_comm, mul_one, smul_mul_assoc, ← pow_two, ← Finset.smul_sum] using h
  let C (i j : Fin n) := Y i * Y j * Y i * Y j
  let S (i j : Fin n) := Y i * Y j ^ 2 * Y i
  have hp (i j) : C i j + C j i ≤ S i j + S j i := by
    have h := star_mul_self_nonneg (Y i * Y j - Y j * Y i)
    rw [star_sub, star_mul, star_mul, (hY i).star_eq, (hY j).star_eq] at h
    apply sub_nonneg.mp
    convert h using 1
    dsimp [S, C]
    noncomm_ring
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hp i j
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j ↦ C j i), Finset.sum_comm (f := fun i j ↦ S j i)] at h
  have hs : (∑ i, ∑ j, S i j) = ∑ i, Y i * Q * Y i := by
    simp only [S, Q, Finset.mul_sum, Finset.sum_mul]
  rw [hs] at h
  have hcross : (∑ i, ∑ j, C i j) ≤ ∑ i, Y i * Q * Y i := by
    have hh := smul_le_smul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    convert hh using 1 <;> module
  calc
    _ ≤ q • Q + q • Q + q • Q := add_le_add (add_le_add hQ2 hmid) (hcross.trans hmid)
    _ = _ := by module

end
end SquareRootBoundary.FullPass
