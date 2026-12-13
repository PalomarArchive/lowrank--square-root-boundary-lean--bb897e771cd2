module

public import GapCounting
public import WordFactors
public import QuadraticEnergy

/-! # The exact quadratic term of the normalized shuffled mean -/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open SquareRootBoundary.Energy
noncomputable section

theorem maskMean_as {k n d : ℕ} (B : Mat d) (X : Fin n → Mat d) (s : List Bool)
    (h : marks s = k) : maskMean B X s =
      (Fintype.card (Fin k ↪ Fin n) : ℝ)⁻¹ • ∑ e : Fin k ↪ Fin n,
      sequenceProduct B s (extended (fun j ↦ X (e j))) := by
  subst k; simp only [maskMean, product_eq_extended]

theorem degree_zero {n d : ℕ} (B : Mat d) (X : Fin n → Mat d) (m : ℕ) :
    (∑ s ∈ ofDegree m 0, maskMean B X s) = B ^ m := by
  rw [ofDegree_zero, Finset.sum_singleton, maskMean_as B X _ (marks_zeros m)]
  simp [sequence_quiet]

theorem degree_one {m n d : ℕ} (B : Mat d) (X : Fin n → Mat d) (hX : ∑ i, X i = 0) :
    (∑ s ∈ ofDegree m 1, maskMean B X s) = 0 := by
  rw [show 1 = 0 + 1 by rfl, sum_first_gap]
  apply Finset.sum_eq_zero; intro a _
  rw [ofDegree_zero, Finset.sum_singleton]
  let c := m-1-a
  let s := List.replicate a false ++ true :: List.replicate c false
  have hk : marks s = 1 := by simp only [s, marks_append, marks_zeros, marks, Nat.zero_add]
  change maskMean B X s = 0
  rw [maskMean_as B X s hk]
  have hw (e : Fin 1 ↪ Fin n) :
      sequenceProduct B s (extended (fun j ↦ X (e j))) = B ^ a * X (e 0) * B ^ c := by
    simp only [s, sequence_append, sequence_quiet, sequenceProduct, marks_zeros, add_zero]
    simp [extended, mul_assoc]
  have he : (∑ e : Fin 1 ↪ Fin n, X (e 0)) = ∑ i, X i :=
    Fintype.sum_equiv Equiv.uniqueEmbeddingEquivResult _ _ (fun _ ↦ rfl)
  simp_rw [hw, ← Finset.sum_mul, ← Finset.mul_sum, he, hX, mul_zero, zero_mul, smul_zero]

theorem maskMean_two {n d : ℕ} (hn : 2 ≤ n) (B : Mat d) (X : Fin n → Mat d)
    (hX : ∑ i, X i = 0) (a b c : ℕ) :
    maskMean B X (List.replicate a false ++ true :: (List.replicate b false ++ true :: List.replicate c false)) =
    -(((n : ℝ) * (n-1 : ℝ))⁻¹ • ∑ i, B^a * middle B (X i) b * B^c) := by
  let s := List.replicate a false ++ true :: (List.replicate b false ++ true :: List.replicate c false)
  have hk : marks s = 2 := by simp only [s, marks_append, marks_zeros, marks, Nat.zero_add]
  change maskMean B X s = _
  rw [maskMean_as B X s hk]
  let W := fun i j ↦ B^a * X i * B^b * X j * B^c
  have hw (e : Fin 2 ↪ Fin n) :
      sequenceProduct B s (extended (fun j ↦ X (e j))) = W (e 0) (e 1) := by
    simp only [s, W, sequence_append, sequence_quiet, sequenceProduct, marks_zeros, add_zero]
    simp [extended, mul_assoc]
  have hall : ∀ i, ∑ j, W j i = 0 := by
    intro i
    simp only [W, ← Finset.sum_mul, ← Finset.mul_sum, hX, mul_zero, zero_mul]
  have hdiag (i) : W i i = B^a * middle B (X i) b * B^c := by simp [W,middle,mul_assoc]
  simp_rw [hw, two_slot_sum W, hall, hdiag]
  simp [Fintype.card_embedding_eq, Nat.descFactorial_succ, Nat.cast_sub (by omega : 1 ≤ n), mul_comm]

/-- The total contribution from every pair of marked positions is `-K` in (22). -/
theorem degree_two {m n d : ℕ} (hn : 2 ≤ n) (B : Mat d) (X : Fin n → Mat d)
    (hX : ∑ i, X i = 0) :
    (∑ s ∈ ofDegree m 2, maskMean B X s) = -quadratic m B X := by
  rw [show 2 = 1+1 by rfl, sum_first_gap]
  have first (l : ℕ) (F : List Bool → Mat d) :
      (∑ s ∈ ofDegree l 1, F s) = _ := sum_first_gap l 0 F
  simp_rw [first, ofDegree_zero, Finset.sum_singleton]
  have he (a b : ℕ) : m-1-a-1-b = m-2-a-b := by omega
  simp_rw [he, maskMean_two hn B X hX]
  simp only [Finset.sum_neg_distrib, ← Finset.smul_sum, quadratic, gapSum]
  rw [sum_gap_pairs m (fun a b c ↦ ∑ i, B^a * middle B (X i) b * B^c)]

/-- The remaining degrees start at three for every pass of length at least two. -/
theorem decomposition {m n d : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (B : Mat d) (X : Fin n → Mat d)
    (hX : ∑ i, X i = 0) :
    shuffled m (fun i ↦ B + X i) - B ^ m + quadratic m B X =
      ∑ r ∈ Finset.range (m-2), ∑ s ∈ ofDegree m (r+3), maskMean B X s := by
  rw [shuffled_expansion hmn, sum_by_degree]
  have he : m+1 = 3+(m-2) := by omega
  rw [he, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    degree_zero, degree_one B X hX, degree_two (by omega : 2 ≤ n) B X hX, add_zero,
    Nat.add_comm 3]
  abel

/-- The average of Hermitian update products is Hermitian by word reversal. -/
theorem shuffled_selfAdjoint {m n d : ℕ} (A : Fin n → Mat d) (hA : ∀ i, IsSelfAdjoint (A i)) :
    IsSelfAdjoint (shuffled m A) := by
  have hw (l : List (Fin n)) : star (word A l) = (l.map A).prod := by
    induction l with
    | nil => simp [word]
    | cons i l ih =>
      simp only [word, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, star_mul, (hA i).star_eq] at ih ⊢
      rw [ih]
  change star (shuffled m A) = shuffled m A
  conv_lhs => rw [shuffled, star_smul, star_trivial, star_sum]
  rw [shuffled_forward]
  simp only [hw, List.map_ofFn, Function.comp_def]

end
end SquareRootBoundary.Expansion
