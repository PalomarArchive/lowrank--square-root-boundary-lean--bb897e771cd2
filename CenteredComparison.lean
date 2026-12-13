module

public import SamplingMeans
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Centering, the quadratic correction, and exact short-pass radii -/

@[expose] public section
namespace SquareRootBoundary
open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- The independent ordered-word mean from equation (5). -/
def independent {n d : ℕ} (m : ℕ) (A : Fin n → Mat d) : Mat d :=
  ((n : ℝ)⁻¹ ^ m) • ∑ f : Fin m → Fin n, word A (List.ofFn f)

theorem independent_eq_pow {n d : ℕ} (m : ℕ) (A : Fin n → Mat d) :
    independent m A = mean A ^ m := by
  have h (k : ℕ) : ∑ f : Fin k → Fin n, word A (List.ofFn f) = (∑ i, A i) ^ k := by
    induction k with
    | zero => simp [word]
    | succ k ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin n)).sum_comp]
      change (∑ p : Fin n × (Fin k → Fin n), word A (List.ofFn (Fin.cons p.1 p.2))) = _
      rw [Fintype.sum_prod_type]
      have hw (i : Fin n) (f : Fin k → Fin n) :
          word A (List.ofFn (Fin.cons i f)) = word A (List.ofFn f) * A i := by
        simp [word, List.ofFn_succ, Function.comp_def]
      simp_rw [hw, ← Finset.sum_mul, ih, ← Finset.mul_sum, pow_succ]
  rw [independent, h, mean, smul_pow]

theorem mean_nonneg {n d : ℕ} {A : Fin n → Mat d} (hA : ∀ i, 0 ≤ A i) : 0 ≤ mean A :=
  smul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ ↦ hA i))

theorem mean_le_one {n d : ℕ} (hn : 0 < n) {A : Fin n → Mat d} (hA : ∀ i, A i ≤ 1) :
    mean A ≤ 1 := by
  rw [← mean_const (d := d) hn 1]
  exact smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hA i) (by positivity)

theorem steps_nonneg {n d : ℕ} {M : Fin n → Mat d} {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hM : ∀ i, M i ≤ 1) (i : Fin n) : 0 ≤ step η M i := by
  apply sub_nonneg.mpr
  calc η • M i ≤ η • 1 := smul_le_smul_of_nonneg_left (hM i) hη
       _ ≤ 1 := by simpa using smul_le_smul_of_nonneg_right hη' (zero_le_one : (0 : Mat d) ≤ 1)

theorem norm_independent {n d : ℕ} {A : Fin n → Mat d} (hA : ∀ i, 0 ≤ A i) {m : ℕ}
    (hm : 0 < m) : ‖independent m A‖ = ‖mean A‖ ^ m := by
  rw [independent_eq_pow]
  exact CFC.norm_pow (𝕜 := ℝ) _ m hm.ne' (.of_nonneg (mean_nonneg hA))

/-- The exact off-diagonal sum, retaining the order of the two factors. -/
theorem two_slot_sum {n : ℕ} {V : Type*} [AddCommGroup V] (F : Fin n → Fin n → V) :
    (∑ f : Fin 2 ↪ Fin n, F (f 0) (f 1)) = (∑ i, ∑ j, F j i) - ∑ i, F i i := by
  classical
  let e : (Fin 2 ↪ Fin n) ≃ {p : Fin n × Fin n // p.1 ≠ p.2} :=
    { toFun := fun f ↦ ⟨(f 1, f 0), fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (f.injective h)⟩
      invFun := fun p ↦ ⟨![p.1.2, p.1.1], by
        intro i j h
        have hne := p.2
        fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_one]⟩
      left_inv := by intro f; ext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  have h₁ := Fintype.sum_equiv e (fun f ↦ F (f 0) (f 1))
    (fun p ↦ F p.1.2 p.1.1) (fun _ ↦ rfl)
  rw [h₁, eq_sub_iff_add_eq]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) (fun p ↦ F p.2 p.1)
  have hdiag : (∑ p : {p : Fin n × Fin n // ¬p.1 ≠ p.2}, F p.1.2 p.1.1) =
      ∑ i, F i i := by
    let diag : {p : Fin n × Fin n // ¬p.1 ≠ p.2} ≃ Fin n :=
      { toFun := fun p ↦ p.1.1
        invFun := fun i ↦ ⟨(i,i), by simp⟩
        left_inv := by
          rintro ⟨⟨i,j⟩,h⟩
          have he : i = j := not_not.mp h
          subst j
          rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv diag _ _ (fun p ↦ by simp [diag, not_not.mp p.2])
  rw [← hdiag, hsplit, Fintype.sum_prod_type]

theorem two_sum {n d : ℕ} (A : Fin n → Mat d) :
    (∑ f : Fin 2 ↪ Fin n, word A (List.ofFn f)) = (∑ i, A i) ^ 2 - ∑ i, A i ^ 2 := by
  have h (f : Fin 2 ↪ Fin n) : word A (List.ofFn f) = A (f 1) * A (f 0) := by
    simp [word, List.ofFn_succ]
  simp_rw [h]
  rw [two_slot_sum (fun i j ↦ A j * A i), pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum, pow_two]

/-- Equation (7) is exact at two steps, including its finite-population denominator. -/
theorem shuffled_two {n d : ℕ} (hn : 2 ≤ n) (A : Fin n → Mat d) :
    shuffled 2 A = ((n : ℝ) * (n - 1 : ℝ))⁻¹ • ((∑ i, A i)^2 - ∑ i, A i^2) := by
  rw [shuffled, two_sum]
  congr 2
  simp [Nat.descFactorial_succ, Nat.cast_sub (by omega : 1 ≤ n), mul_comm]

theorem sum_centered_sq {n d : ℕ} (hn : 0 < n) (A : Fin n → Mat d) :
    ∑ i, (A i - mean A) ^ 2 = ∑ i, A i ^ 2 - (n : ℝ) • mean A ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsum : ∑ i, A i = (n : ℝ) • mean A := by simp [mean, smul_smul, hn0]
  have he (i : Fin n) : (A i - mean A)^2 = A i ^ 2 - A i * mean A -
      mean A * A i + mean A ^ 2 := by noncomm_ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, hsum, smul_mul_assoc, mul_smul_comm, ← pow_two]
  abel

theorem norm_le_of_order {d : ℕ} {X : Mat d} {r : ℝ} (hX : IsSelfAdjoint X)
    (hr : 0 ≤ r) (hl : -(r • (1 : Mat d)) ≤ X) (hu : X ≤ r • 1) : ‖X‖ ≤ r := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl h =>
    have : X = 0 := Subsingleton.elim _ _
    subst X
    simpa using hr
  | inr h =>
    rw [← Algebra.algebraMap_eq_smul_one] at hu hl
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum X hX with hp | hp
    · exact (le_algebraMap_iff_spectrum_le hX).mp hu _ hp
    · rw [← map_neg] at hl
      exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum hX).mp hl _ hp)

/-- The negative quadratic correction in the two-step shuffled mean. -/
theorem shuffled_two_centered {n d : ℕ} (hn : 2 ≤ n) (A : Fin n → Mat d) :
    shuffled 2 A = mean A ^ 2 - ((n : ℝ) * (n - 1 : ℝ))⁻¹ • ∑ i, (A i - mean A)^2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hsum : ∑ i, A i = (n : ℝ) • mean A := by simp [mean, smul_smul, hn0]
  rw [shuffled_two hn, sum_centered_sq (by omega), hsum, smul_pow, smul_sub, smul_sub,
    smul_smul, smul_smul]
  have hc : ((n : ℝ) * (n - 1))⁻¹ * n^2 = 1 + ((n : ℝ) * (n - 1))⁻¹ * n := by
    field_simp
    ring
  rw [hc, add_smul, one_smul]
  abel

set_option maxHeartbeats 450000 in
/-- For any PSD factors, the two-step shuffled mean has norm bounded by the squared mean norm. -/
theorem norm_shuffled_two {n d : ℕ} (hn : 2 ≤ n) {A : Fin n → Mat d} (hA : ∀ i, 0 ≤ A i) :
    ‖shuffled 2 A‖ ≤ ‖mean A‖ ^ 2 := by
  let G := mean A
  let r := ‖G‖
  let T := ∑ i, A i
  let c := ((n : ℝ) * (n - 1 : ℝ))⁻¹
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnpos : 0 < (n : ℝ) - 1 := by linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hg : IsSelfAdjoint G := .of_nonneg (mean_nonneg hA)
  have ht : T = (n : ℝ) • G := by simp [T, G, mean, smul_smul, hn0]
  have hU : shuffled 2 A ≤ G ^ 2 := by
    rw [shuffled_two_centered hn]
    apply sub_le_self
    exact smul_nonneg hc (Finset.sum_nonneg fun i _ ↦
      ((IsSelfAdjoint.of_nonneg (hA i)).sub hg).sq_nonneg)
  have hsa : IsSelfAdjoint (shuffled 2 A) := by
    rw [shuffled_two hn]
    apply IsSelfAdjoint.smul (IsSelfAdjoint.all _)
    apply IsSelfAdjoint.sub
    · exact (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ hA i)).pow 2
    · exact .of_nonneg (Finset.sum_nonneg fun i _ ↦ (IsSelfAdjoint.of_nonneg (hA i)).sq_nonneg)
  apply norm_le_of_order hsa (sq_nonneg _)
  · have hTle : T ≤ ((n : ℝ) * r) • (1 : Mat d) := by
      have hu := IsSelfAdjoint.le_algebraMap_norm_self G hg
      rw [Algebra.algebraMap_eq_smul_one] at hu
      rw [ht, ← smul_smul]
      exact smul_le_smul_of_nonneg_left hu (Nat.cast_nonneg n)
    have hSq (i : Fin n) : A i ^ 2 ≤ ((n : ℝ) * r) • A i := by
      have hai : A i ≤ T := Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_univ i)
      have hdiff : 0 ≤ algebraMap ℝ (Mat d) ((n : ℝ) * r) - A i := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact sub_nonneg.mpr (hai.trans hTle)
      have hm := Commute.mul_nonneg (hA i) hdiff
        ((Algebra.commute_algebraMap_right _ _).sub_right (Commute.refl (A i)))
      simpa only [mul_sub, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, ← pow_two, sub_nonneg] using hm
    have hSum : ∑ i, A i ^ 2 ≤ ((n : ℝ) * r) • T := by
      simpa [T, Finset.smul_sum] using Finset.sum_le_sum (fun i _ ↦ hSq i)
    have htadj : IsSelfAdjoint T := .of_nonneg (Finset.sum_nonneg fun i _ ↦ hA i)
    let u := (n : ℝ) * r / 2
    have hus : IsSelfAdjoint (u • (1 : Mat d)) := IsSelfAdjoint.smul (IsSelfAdjoint.all u) (.one _)
    have hpos := (htadj.sub hus).sq_nonneg
    have heq : (T - u • (1 : Mat d)) ^ 2 = T ^ 2 - ((n : ℝ) * r) • T + u ^ 2 • 1 := by
      dsimp [u]
      simp only [pow_two, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      module
    rw [heq] at hpos
    have hLo : -(u ^ 2 • (1 : Mat d)) ≤ T ^ 2 - ∑ i, A i ^ 2 :=
      calc
        _ ≤ T ^ 2 - ((n : ℝ) * r) • T := (neg_le_iff_add_nonneg.mpr hpos)
        _ ≤ _ := sub_le_sub_left hSum _
    have hc' : c * u ^ 2 ≤ r ^ 2 := by
      dsimp [c,u]
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
      have hcoef : 0 ≤ (n : ℝ) * (3 * n - 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith [mul_nonneg (sq_nonneg r) hcoef]
    rw [shuffled_two hn]
    calc
      _ ≤ -((c * u ^ 2) • (1 : Mat d)) :=
        neg_le_neg (smul_le_smul_of_nonneg_right hc' zero_le_one)
      _ = c • (-(u ^ 2 • (1 : Mat d))) := by rw [smul_neg, smul_smul]
      _ ≤ _ := smul_le_smul_of_nonneg_left hLo hc
  · have hu := IsSelfAdjoint.le_algebraMap_norm_self _ (hg.pow 2)
    rw [Algebra.algebraMap_eq_smul_one, CFC.norm_pow (𝕜 := ℝ) G 2 (by decide) hg] at hu
    exact hU.trans hu

/-- For one or two updates the exact universal radius in (11) is one. -/
theorem radius_short {m n : ℕ} (hm : 1 ≤ m) (hm2 : m ≤ 2) (hmn : m ≤ n) :
    radius m n = 1 := by
  apply le_antisymm (radius_le_one m n)
  apply le_csSup (show BddAbove _ from ⟨1, fun a ha ↦ ha.1.2⟩)
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  intro η hη d M _ hM
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
  · simp [shuffled_one]
  · exact norm_shuffled_two hmn (steps_nonneg hη.1 hη.2 hM)

end
end SquareRootBoundary
