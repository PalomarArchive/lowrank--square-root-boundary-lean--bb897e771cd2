module

public import GapCounting
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The full-pass factorial expansion and its cycle majorant -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Expansion Equiv
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

private theorem maskProduct_one {R : Type*} [Monoid R] (s : List Bool)
    (f : Fin (marks s) → R) : maskProduct 1 s f = (List.ofFn f).prod := by
  induction s with
  | nil => simp [maskProduct, marks]
  | cons b s ih =>
    cases b with
    | false => simpa only [maskProduct, one_mul] using ih f
    | true => rw [maskProduct, List.ofFn_succ, List.prod_cons, ih]

/-- The homogeneous degree-k coefficient of a complete pass. -/
def fullTerm {n d : ℕ} (X : Fin n → Mat d) (k : ℕ) : Mat d :=
  (k.factorial : ℝ)⁻¹ • ∑ f : Fin k ↪ Fin n, (List.ofFn (fun j ↦ X (f j))).prod

theorem full_expansion {n d : ℕ} (X : Fin n → Mat d) :
    shuffled n (fun i ↦ 1 + X i) = ∑ k ∈ Finset.range (n + 1), fullTerm X k := by
  rw [shuffled_expansion le_rfl, sum_by_degree]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  let W (r : ℕ) := (n.descFactorial r : ℝ)⁻¹ • ∑ f : Fin r ↪ Fin n, (List.ofFn fun j ↦ X (f j)).prod
  have hh (s : List Bool) (hs : s ∈ ofDegree n k) : maskMean 1 X s = W k := by
    have hm := (mem_ofDegree s n k).mp hs
    simp only [maskMean, maskProduct_one, Fintype.card_embedding_eq, Fintype.card_fin]
    exact congrArg W hm.2
  rw [Finset.sum_congr rfl hh, Finset.sum_const, degree_card, ← Nat.cast_smul_eq_nsmul ℝ]
  dsimp only [W, fullTerm]
  rw [smul_smul, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  congr 1
  have hp : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  field_simp

theorem fullTerm_eq_zero {n d k : ℕ} (X : Fin n → Mat d) (hk : n < k) : fullTerm X k = 0 := by
  let _ : IsEmpty (Fin k ↪ Fin n) := ⟨fun e ↦ by
    have h := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at h
    omega⟩
  simp [fullTerm]

/-- Each orbit, including every fixed point, receives one independent color. -/
abbrev Cycle {k : ℕ} (p : Perm (Fin k)) := Quotient (Perm.SameCycle.setoid p)

private def colorEquiv {k N : ℕ} (p : Perm (Fin k)) :
    {f : Fin k → Fin N // compatible p f} ≃ (Cycle p → Fin N) where
  toFun f := Quotient.lift f.val (by
    intro x y h
    obtain ⟨j, _, rfl⟩ := (show p.SameCycle x y from h).exists_pow_eq'
    have he (t : ℕ) (a : Fin k) : f.1 ((p ^ t) a) = f.1 a := by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', Perm.mul_apply, f.property, ih]
    exact (he j x).symm)
  invFun g := ⟨fun x ↦ g (Quotient.mk _ x), fun x ↦ congrArg g (Quotient.sound
    (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl p x)))⟩
  left_inv _ := rfl
  right_inv g := funext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

theorem color_count {k : ℕ} (N : ℕ) (p : Perm (Fin k)) :
    (∑ f : Fin k → Fin N, if compatible p f then 1 else 0) = N ^ Nat.card (Cycle p) := by
  classical
  have h := Nat.card_congr (colorEquiv (N := N) p)
  simpa [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

private theorem compatible_insert_zero {k N : ℕ} (p : Perm (Fin k)) (a : Fin N) (g : Fin k → Fin N) :
    compatible (Perm.decomposeFin.symm (0, p)) (Fin.cons a g) ↔ compatible p g := by
  constructor
  · intro h j
    simpa using h j.succ
  · intro h j
    refine Fin.cases (by simp) (fun i ↦ ?_) j
    simpa using h i

private theorem compatible_insert_succ {k N : ℕ} (p : Perm (Fin k)) (j : Fin k) (a : Fin N)
    (g : Fin k → Fin N) :
    compatible (Perm.decomposeFin.symm (j.succ, p)) (Fin.cons a g) ↔ a = g j ∧ compatible p g := by
  have he (ha : a = g j) (i : Fin k) :
      Fin.cons (α := fun _ : Fin (k + 1) ↦ Fin N) a g (swap 0 j.succ (p i).succ) = g (p i) := by
    by_cases h : p i = j
    · simp [h, ha]
    · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun e ↦ h (Fin.succ_inj.mp e))]
      rfl
  constructor
  · intro h
    have ha : a = g j := by simpa using (h 0).symm
    refine ⟨ha, fun i ↦ ?_⟩
    simpa only [Perm.decomposeFin_symm_apply_succ, he ha, Fin.cons_succ] using h i.succ
  · rintro ⟨ha, hg⟩ t
    refine Fin.cases (by simp [ha]) (fun i ↦ ?_) t
    simpa only [Perm.decomposeFin_symm_apply_succ, he ha, Fin.cons_succ] using hg i

/-- Cycle-coloring identity, including all singleton cycles. -/
theorem sum_cycle_weights (N k : ℕ) :
    (∑ p : Perm (Fin k), N ^ Nat.card (Cycle p)) = N.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let W (p : Perm (Fin k)) := N ^ Nat.card (Cycle p)
    have hcolor (j : Fin (k + 1)) (p : Perm (Fin k)) :
        N ^ Nat.card (Cycle (Perm.decomposeFin.symm (j, p))) =
          if j = 0 then N * W p else W p := by
      rw [← color_count, ← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin N)).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      change (∑ g : Fin k → Fin N, ∑ a : Fin N,
        if compatible (Perm.decomposeFin.symm (j, p)) (Fin.cons a g) then 1 else 0) = _
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp only [compatible_insert_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, color_count, ite_true]
        rfl
      · simp only [compatible_insert_succ, ite_and, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Fin.succ_ne_zero, ite_false, color_count]
        rfl
    rw [← Perm.decomposeFin.symm.sum_comp (fun p : Perm (Fin (k + 1)) ↦ N ^ Nat.card (Cycle p)),
      Fintype.sum_prod_type]
    simp only [hcolor, Fin.sum_univ_succ, Fin.succ_ne_zero, ite_false, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, W, ih,
      Nat.ascFactorial_succ, Nat.cast_id]
    ring

private def cycleMajorant (N m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (m + 2) * (N.ascFactorial (m + 2) : ℝ) / (m.factorial : ℝ)

private theorem summable_cycleMajorant (N : ℕ) : Summable (cycleMajorant N) := by
  have h := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) (N + 1)
    (r := 1 / 2) (by norm_num)
  apply (h.mul_left ((N.ascFactorial 2 : ℝ) / 4)).congr
  intro m
  have he : N.ascFactorial (m + 2) =
      N.ascFactorial 2 * (m.factorial * (m + (N + 1)).choose (N + 1)) := by
    rw [Nat.add_comm m 2, ← Nat.ascFactorial_mul_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose (N+1)]
    rw [Nat.add_comm (N+1) m, ← Nat.choose_symm_add]
  rw [cycleMajorant, he, pow_add]
  push_cast
  have hp : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem long_cycle_weight {C δ : ℝ} {n N k j : ℕ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : δ ≤ 1 / 2) (hnδ : n * δ ^ 2 ≤ C) (hN : 4 * C ≤ N) (hN' : 1 ≤ N)
    (hj : 0 < j) (hk : 2 * j < k) :
    (n : ℝ) ^ (j - 1) * δ ^ (k - 2) ≤ 8 * δ * (1 / 2 : ℝ) ^ k * (N : ℝ) ^ j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let b := k - (2 * a + 3)
  have he : k = 2 * a + 3 + b := by dsimp [b]; omega
  have h₁ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg δ)) hnδ a
  have h₂ := pow_le_pow_left₀ hδ hs b
  have h₃ := pow_le_pow_left₀ hC (by linarith : C ≤ (N : ℝ) * (1 / 2 : ℝ) ^ 2) a
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN'
  calc
    _ = ((n : ℝ) * δ ^ 2) ^ a * δ ^ b * δ := by
      rw [show k - 2 = 2 * a + b + 1 by omega, pow_succ, pow_add, pow_mul, mul_pow]
      simp only [Nat.succ_sub_one]
      ring
    _ ≤ (((N : ℝ) * (1 / 2 : ℝ) ^ 2) ^ a * (1 / 2 : ℝ) ^ b) * δ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (h₁.trans h₃) h₂ (pow_nonneg hδ _) (by positivity)) hδ
    _ ≤ _ * (N : ℝ) := le_mul_of_one_le_right (by positivity) hN1
    _ = _ := by rw [he, pow_add, pow_add, pow_mul, pow_succ (N : ℝ) a, mul_pow]; ring

/-- The dimension-independent O(δ) bound for the sum of the long-cycle coefficients.
Here m is the number of positions between the two retained endpoints. -/
theorem long_cycle_majorant {C : ℝ} (hC : 0 ≤ C) :
    ∃ K ≥ (0 : ℝ), ∀ (n : ℕ) {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → n * δ ^ 2 ≤ C →
      let term := fun m : ℕ ↦
        (∑ p : Perm (Fin (m + 2)), if 2 * Nat.card (Cycle p) < m + 2 then
          (n : ℝ) ^ (Nat.card (Cycle p) - 1) * δ ^ m else 0) / (m.factorial : ℝ)
      Summable term ∧ ∑' m, term m ≤ K * δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (4 * C))
  have hN1 : 1 ≤ N := by exact_mod_cast ((le_max_left _ _).trans hN.le : (1 : ℝ) ≤ N)
  have hNC : 4 * C ≤ N := (le_max_right _ _).trans hN.le
  refine ⟨8 * ∑' m, cycleMajorant N m, mul_nonneg (by norm_num)
    (tsum_nonneg fun m ↦ by unfold cycleMajorant; positivity), ?_⟩
  intro n δ hδ hs hnδ term
  have hmajor (m) : term m ≤ (8 * δ) * cycleMajorant N m := by
    have hb (p : Perm (Fin (m + 2))) :
        (if 2 * Nat.card (Cycle p) < m + 2 then
          (n : ℝ) ^ (Nat.card (Cycle p) - 1) * δ ^ m else 0) ≤
            (8 * δ * (1 / 2 : ℝ) ^ (m + 2)) * (N : ℝ) ^ Nat.card (Cycle p) := by
      split_ifs with hp
      · exact long_cycle_weight hC hδ hs hnδ hNC hN1 Nat.card_pos hp
      · positivity
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ hb p
    rw [← Finset.mul_sum] at hsum
    have hcount : (∑ p : Perm (Fin (m + 2)), (N : ℝ) ^ Nat.card (Cycle p)) =
        N.ascFactorial (m + 2) := by exact_mod_cast sum_cycle_weights N (m + 2)
    rw [hcount] at hsum
    exact (div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ (m.factorial : ℝ))).trans_eq
      (by dsimp [cycleMajorant]; ring)
  have hn (m) : 0 ≤ term m := by
    dsimp [term]
    exact div_nonneg (Finset.sum_nonneg fun p _ ↦ by split_ifs <;> positivity) (by positivity)
  have hm := (summable_cycleMajorant N).mul_left (8 * δ)
  have h := Summable.of_nonneg_of_le hn hmajor hm
  exact ⟨h, (h.tsum_le_tsum hmajor hm).trans_eq (by rw [tsum_mul_left]; ring)⟩

end
end SquareRootBoundary.FullPass
