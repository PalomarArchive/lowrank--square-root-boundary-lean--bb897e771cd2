module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-! # The shuffled noncommutative arithmetic–geometric mean -/

@[expose] public section

namespace SquareRootBoundary

open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

noncomputable section

/-- Complex square matrices, equipped with the Euclidean operator norm and the Loewner order. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The arithmetic mean of a finite family. -/
def mean {n d : ℕ} (A : Fin n → Mat d) : Mat d := (n : ℝ)⁻¹ • ∑ i, A i

/-- An ordered word is written in chronological order, with the last update on the left. -/
def word {n d : ℕ} (A : Fin n → Mat d) (l : List (Fin n)) : Mat d :=
  (l.reverse.map A).prod

/-- Equation (4), averaging all ordered injections with equal weight. -/
def shuffled {n d : ℕ} (m : ℕ) (A : Fin n → Mat d) : Mat d :=
  (Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ • ∑ f : Fin m ↪ Fin n, word A (List.ofFn f)

/-- The component update for a quadratic with Hessian `M i`. -/
def step {n d : ℕ} (η : ℝ) (M : Fin n → Mat d) (i : Fin n) : Mat d := 1 - η • M i

/-- The comparison at one fixed step size, uniformly over dimension and component Hessians. -/
def Comparison (m n : ℕ) (η : ℝ) : Prop :=
  ∀ (d : ℕ) (M : Fin n → Mat d), (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) →
    ‖shuffled m (step η M)‖ ≤ ‖mean (step η M)‖ ^ m

/-- Equation (11) requires the comparison throughout the closed interval from zero to `r`. -/
def radius (m n : ℕ) : ℝ :=
  sSup {r ∈ Set.Icc (0 : ℝ) 1 | ∀ η ∈ Set.Icc 0 r, Comparison m n η}

theorem tupleCard_pos {m n : ℕ} (hmn : m ≤ n) :
    0 < (Fintype.card (Fin m ↪ Fin n) : ℝ) := by
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
  exact_mod_cast Fintype.card_pos

theorem mean_const {n d : ℕ} (hn : 0 < n) (T : Mat d) : mean (fun _ : Fin n ↦ T) = T := by
  have h : (n : ℝ) ≠ 0 := by positivity
  simp [mean, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, h]

theorem shuffled_const {m n d : ℕ} (hmn : m ≤ n) (T : Mat d) :
    shuffled m (fun _ : Fin n ↦ T) = T ^ m := by
  have h := (tupleCard_pos hmn).ne'
  simp only [shuffled, word, List.map_const', List.length_reverse, List.length_ofFn,
    List.prod_replicate, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ h, one_smul]

theorem shuffled_one {n d : ℕ} (A : Fin n → Mat d) : shuffled 1 A = mean A := by
  simp only [shuffled, mean, word, List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_one]
  congr 1
  exact Fintype.sum_equiv Equiv.uniqueEmbeddingEquivResult _ _ (fun _ ↦ rfl)

theorem mean_step {n d : ℕ} (hn : 0 < n) (η : ℝ) (M : Fin n → Mat d) :
    mean (step η M) = 1 - η • mean M := by
  have h := mean_const (d := d) hn 1
  simp only [mean, step, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub] at h ⊢
  rw [h, smul_comm]

theorem word_smul {n d : ℕ} (r : ℝ) (A : Fin n → Mat d) (l : List (Fin n)) :
    word (fun i ↦ r • A i) l = r ^ l.length • word A l := by
  suffices ∀ t : List (Fin n), (t.map (fun i ↦ r • A i)).prod =
      r ^ t.length • (t.map A).prod by simpa [word] using this l.reverse
  intro t
  induction t with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, smul_mul_assoc,
      mul_smul_comm, smul_smul, pow_succ]

theorem shuffled_smul {m n d : ℕ} (r : ℝ) (A : Fin n → Mat d) :
    shuffled m (fun i ↦ r • A i) = r ^ m • shuffled m A := by
  simp only [shuffled, word_smul, List.length_ofFn, ← Finset.smul_sum]
  rw [smul_comm]

theorem comparison_zero {m n : ℕ} (hn : 0 < n) (hmn : m ≤ n) : Comparison m n 0 := by
  intro d M _ _
  have hs : step 0 M = fun _ ↦ 1 := by funext i; simp [step]
  rw [hs, shuffled_const hmn, mean_const hn, one_pow]
  by_cases hd : d = 0
  · subst d
    simp [Subsingleton.elim (1 : Mat 0) 0]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    simp

theorem radius_le_one (m n : ℕ) : radius m n ≤ 1 := by
  apply Real.sSup_le
  · exact fun r hr ↦ hr.1.2
  · norm_num

theorem radius_le_of_failure {m n : ℕ} {η : ℝ} (hη : 0 ≤ η) (h : ¬ Comparison m n η) :
    radius m n ≤ η := by
  apply Real.sSup_le _ hη
  intro r hr
  by_contra! hlt
  exact h (hr.2 η ⟨hη, hlt.le⟩)

end
end SquareRootBoundary
