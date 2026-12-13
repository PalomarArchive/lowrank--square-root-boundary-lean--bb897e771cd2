module

public import FullPassMultiplicity

/-! # The total weight of centered words with a repeated label of multiplicity at least three -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Finset
open scoped BigOperators Classical
noncomputable section

def longCollision {n : ℕ} (c : Fin n → ℕ) : Prop := (∀ i, c i ≠ 1) ∧ ∃ i, 3 ≤ c i

private theorem geom_tail {δ : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/2) (a N : ℕ) :
    (∑ j ∈ range N, if a ≤ j then δ^j else 0) ≤ 2 * δ^a := by
  by_cases hN : a ≤ N
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [sum_range_add]
    have hz : (∑ j ∈ range a, if a ≤ j then δ^j else 0) = 0 :=
      sum_eq_zero fun j hj ↦ ite_eq_right (not_le.mpr (mem_range.mp hj))
    rw [hz, zero_add]
    simp only [Nat.le_add_right, ↓reduceIte, pow_add, ← mul_sum]
    have hlt : δ < 1 := by linarith
    have hg := hasSum_geometric_of_lt_one hδ hlt
    have hb := hg.summable.sum_le_tsum (range r) (fun j _ ↦ pow_nonneg hδ j)
    rw [hg.tsum_eq] at hb
    have hinv : (1-δ)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left (hb.trans hinv) (pow_nonneg hδ a)).trans_eq (mul_comm ..)
  · rw [sum_eq_zero (fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega))]
    positivity

private def oneWeight {n : ℕ} (δ : ℝ) (i j : Fin n) (m : ℕ) : ℝ :=
  if i = j then (if 3 ≤ m then δ^m else 0) else (if m = 1 then 0 else δ^m)

private theorem weight_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (i j : Fin n) (m : ℕ) :
    0 ≤ oneWeight δ i j m := by unfold oneWeight; split_ifs <;> positivity

private theorem weight_sum {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/2)
    (N : ℕ) (i j : Fin n) :
    (∑ r : Fin (N+1), oneWeight δ i j r) ≤
      if i = j then 2 * δ^3 else Real.exp (2 * δ^2) := by
  by_cases h : i = j
  · simp only [oneWeight, ite_eq_left h]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ if 3 ≤ r then δ ^ r else 0)]
    exact geom_tail hδ hs 3 (N+1)
  · rw [ite_eq_right h]
    have hi (r : ℕ) : (if r = 1 then (0 : ℝ) else δ^r) ≤
        (if r = 0 then 1 else 0) + (if 2 ≤ r then δ^r else 0) := by
      rcases r with _ | _ | r <;> simp
    calc
      _ = ∑ r ∈ range (N+1), if r = 1 then (0 : ℝ) else δ^r := by
        simp only [oneWeight, ite_eq_right h]
        exact Fin.sum_univ_eq_sum_range (fun r ↦ if r = 1 then (0 : ℝ) else δ^r) (N+1)
      _ ≤ _ := sum_le_sum fun r (_ : r ∈ range (N+1)) ↦ hi r
      _ ≤ 1 + 2 * δ^2 := by
        rw [sum_add_distrib]
        simpa using geom_tail hδ hs 2 (N+1)
      _ ≤ _ := by linarith [Real.add_one_le_exp (2*δ^2)]

/-- A finite sum bound uniform in the cutoff. Each occupancy containing a long
collision is charged to one of its labels of multiplicity at least three. -/
theorem long_collision_mass {C δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/2)
    (hn : n * δ^2 ≤ C) (N : ℕ) :
    (∑ k ∈ range (N+1), (∑ f : Fin k → Fin n, (∏ i, ((occupancy f i).factorial : ℝ)) *
      (if longCollision (occupancy f) then δ^k else 0)) / (k.factorial : ℝ)) ≤
        n * (2 * δ^3) * Real.exp (2*C) := by
  classical
  let w (c : Fin n → ℕ) : ℝ := if longCollision c then δ^(∑ i, c i) else 0
  have hw (c : Fin n → ℕ) : 0 ≤ w c := by dsimp [w]; split_ifs <;> positivity
  have hgroup (k : ℕ) (hk : k ∈ range (N+1)) :=
    sum_by_occupancy (Nat.le_of_lt_succ (mem_range.mp hk)) w
  have hshape (c : Fin n → ℕ) : w c ≤ ∑ i, ∏ j, oneWeight δ i j (c j) := by
    by_cases hb : longCollision c
    · obtain ⟨i, hi⟩ := hb.2
      have he : ∀ j, oneWeight δ i j (c j) = δ^(c j) := by
        intro j
        by_cases he : i = j
        · subst j; simp [oneWeight, hi]
        · simp [oneWeight, he, hb.1 j]
      exact (show w c = ∏ j, oneWeight δ i j (c j) by
        simp only [w, ite_eq_left hb, he, Finset.prod_pow_eq_pow_sum]).le.trans
        (single_le_sum (fun j _ ↦ prod_nonneg (fun l _ ↦ weight_nonneg hδ j l (c l))) (mem_univ i))
    · rw [show w c = 0 by simp [w, hb]]
      exact sum_nonneg fun i _ ↦ prod_nonneg fun j _ ↦ weight_nonneg hδ i j (c j)
  calc
    _ = ∑ k ∈ range (N+1), ∑ b : Fin n → Fin (N+1),
        if ∑ i, (b i : ℕ) = k then w (fun i ↦ (b i : ℕ)) else 0 := by
      apply sum_congr rfl
      intro k hk
      simpa only [w, occupancy_sum] using hgroup k hk
    _ ≤ ∑ b : Fin n → Fin (N+1), w (fun i ↦ (b i : ℕ)) := by
      rw [sum_comm]
      apply sum_le_sum
      intro b _
      simp only [Finset.sum_ite_eq, Finset.mem_range]
      split_ifs <;> first | exact le_rfl | exact hw _
    _ ≤ ∑ b : Fin n → Fin (N+1), ∑ i, ∏ j, oneWeight δ i j (b j) :=
      sum_le_sum fun b _ ↦ hshape _
    _ = ∑ i, ∏ j, ∑ r : Fin (N+1), oneWeight δ i j r := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ ∑ _i : Fin n, 2 * δ^3 * Real.exp (2*C) := by
      apply sum_le_sum
      intro i _
      have hb := Finset.prod_le_prod₀ (s := Finset.univ)
        (f := fun j ↦ ∑ r : Fin (N+1), oneWeight δ i j r)
        (g := fun j ↦ if i = j then 2 * δ^3 else Real.exp (2*δ^2))
        (fun j _ ↦ sum_nonneg fun r _ ↦ weight_nonneg hδ i j r)
        (fun j _ ↦ weight_sum hδ hs N i j)
      apply hb.trans
      rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hrest (j : Fin n) (hj : j ∈ univ.erase i) :
          (if i = j then 2 * δ^3 else Real.exp (2*δ^2)) = Real.exp (2*δ^2) :=
        ite_eq_right (Ne.symm (mem_erase.mp hj).1)
      rw [prod_congr rfl hrest, prod_const, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hcard : ((univ.erase i).card : ℝ) ≤ n := by
        exact_mod_cast (show (univ.erase i).card ≤ n by simp)
      nlinarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg δ)]
    _ = _ := by simp [mul_assoc]

end
end SquareRootBoundary.FullPass
