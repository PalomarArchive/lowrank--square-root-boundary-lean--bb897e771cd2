module

public import SamplingExpansion
public import Mathlib.Data.Fin.Rev

/-! # The finite expansion by marked positions

A true position contains a perturbation, and a false position contains the fixed mean.
Order and multiplicity are retained. Only the marked labels enter a term.
-/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open Function
noncomputable section

def consEmb (b : Bool) : List Bool ↪ List Bool := ⟨List.cons b, fun _ _ h ↦ (List.cons.inj h).2⟩

@[simp] theorem consEmb_apply (b : Bool) (s : List Bool) : consEmb b s = b :: s := rfl

/-- All binary masks of a fixed pass length. -/
def masks : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 => (masks m).map (consEmb false) ∪ (masks m).map (consEmb true)

@[simp] theorem mem_masks (s : List Bool) (m : ℕ) : s ∈ masks m ↔ s.length = m := by
  induction m generalizing s with
  | zero => simp [masks]
  | succ m ih =>
    cases s with
    | nil => simp [masks]
    | cons b t => cases b <;> simp [masks, ih]

theorem masks_disjoint (m : ℕ) :
    Disjoint ((masks m).map (consEmb false)) ((masks m).map (consEmb true)) := by
  rw [Finset.disjoint_left]
  rintro _ h
  rcases Finset.mem_map.mp h with ⟨s, _, rfl⟩
  simp

/-- Number of perturbations in a marked word. -/
abbrev marks : List Bool → ℕ
  | [] => 0
  | false :: s => marks s
  | true :: s => marks s + 1

@[simp] theorem marks_eq_count (s : List Bool) : marks s = s.count true := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [marks, ih]

theorem marks_le_length (s : List Bool) : marks s ≤ s.length := by
  rw [marks_eq_count]; exact List.count_le_length

/-- Position in the whole pass occupied by each marked factor, numbered from zero. -/
def place : (s : List Bool) → Fin (marks s) → ℕ
  | [], j => Fin.elim0 j
  | false :: s, j => place s j + 1
  | true :: s, j => Fin.cases (motive := fun _ ↦ ℕ) 0 (fun i ↦ place s i + 1) j

theorem place_lt (s : List Bool) (j : Fin (marks s)) : place s j < s.length := by
  induction s with
  | nil => exact Fin.elim0 j
  | cons b s ih =>
    cases b with
    | false => exact Nat.succ_lt_succ (ih j)
    | true => refine Fin.cases (by simp [place]) (fun i ↦ ?_) j; exact Nat.succ_lt_succ (ih i)

theorem place_injective (s : List Bool) : Injective (place s) := by
  induction s with
  | nil => intro j; exact Fin.elim0 j
  | cons b s ih =>
    cases b with
    | false => exact fun _ _ h ↦ ih (Nat.succ.inj h)
    | true =>
      intro i j
      refine Fin.cases (motive := fun i ↦ place (true::s) i = place (true::s) j → i = j) ?_ ?_ i
      · refine Fin.cases (motive := fun j ↦ place (true::s) 0 = place (true::s) j → 0 = j) ?_ ?_ j
        · simp
        · intro t; simp [place]
      · intro t
        refine Fin.cases (motive := fun j ↦ place (true::s) t.succ = place (true::s) j → t.succ = j) ?_ ?_ j
        · simp [place]
        · intro u h; exact congrArg Fin.succ (ih (Nat.succ.inj h))

def slots {m : ℕ} (s : List Bool) (h : s.length = m) : Fin (marks s) ↪ Fin m :=
  ⟨fun j ↦ ⟨place s j, h ▸ place_lt s j⟩, fun _ _ he ↦ place_injective s (congrArg Fin.val he)⟩

/-- Noncommutative product for a fixed mask and a family indexed by the marked slots. -/
def maskProduct {R : Type*} [Monoid R] (B : R) : (s : List Bool) → (Fin (marks s) → R) → R
  | [], _ => 1
  | false :: s, f => B * maskProduct B s f
  | true :: s, f => f 0 * maskProduct B s (fun i ↦ f i.succ)

def positioned {R : Type*} [Monoid R] (B : R) (s : List Bool) (f : ℕ → R) : R :=
  maskProduct B s (fun j ↦ f (place s j))

/-- The full noncommutative binomial expansion, before averaging the labels. -/
theorem expand_product {R : Type*} [Semiring R] (m : ℕ) (B : R) (f : ℕ → R) :
    (List.ofFn (fun i : Fin m ↦ B + f i)).prod =
    ∑ s ∈ masks m, positioned B s f := by
  induction m generalizing f with
  | zero => simp [masks, positioned, maskProduct]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, masks, Finset.sum_union (masks_disjoint m),
      Finset.sum_map, Finset.sum_map]
    change (B + f 0) * (List.ofFn (fun i : Fin m ↦ B + f (i + 1 : ℕ))).prod =
      (∑ s ∈ masks m, B * positioned B s (fun k ↦ f (k+1))) +
        ∑ s ∈ masks m, f 0 * positioned B s (fun k ↦ f (k+1))
    rw [ih (fun k ↦ f (k+1)), add_mul, Finset.mul_sum, Finset.mul_sum]

/-- The normalized contribution of one fixed mask after averaging the marked labels. -/
def maskMean {d n : ℕ} (B : Mat d) (X : Fin n → Mat d) (s : List Bool) : Mat d :=
  (Fintype.card (Fin (marks s) ↪ Fin n) : ℝ)⁻¹ •
    ∑ e : Fin (marks s) ↪ Fin n, maskProduct B s (fun j ↦ X (e j))

/-- Reversing all ordered injections preserves their uniform average. -/
theorem shuffled_forward {m n d : ℕ} (A : Fin n → Mat d) :
    shuffled m A = (Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ •
      ∑ e : Fin m ↪ Fin n, (List.ofFn fun j ↦ A (e j)).prod := by
  unfold shuffled
  congr 1
  apply Fintype.sum_equiv (Fin.revPerm.embeddingCongr (Equiv.refl (Fin n)))
  intro e
  unfold word
  congr 1
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getElem_reverse, Equiv.embeddingCongr, Fin.revPerm, Fin.rev]
  apply congrArg A; apply congrArg e; apply Fin.ext; dsimp; omega

/-- The exact finite expansion (18), with every choice of perturbation positions retained. -/
theorem shuffled_expansion {m n d : ℕ} (hmn : m ≤ n) (B : Mat d) (X : Fin n → Mat d) :
    shuffled m (fun i ↦ B + X i) = ∑ s ∈ masks m, maskMean B X s := by
  classical
  let f := fun (e : Fin m ↪ Fin n) (j : ℕ) ↦ if h : j < m then X (e ⟨j,h⟩) else 0
  have hex (e : Fin m ↪ Fin n) :
      (List.ofFn fun i : Fin m ↦ B + X (e i)).prod = ∑ s ∈ masks m, positioned B s (f e) := by
    convert! expand_product m B (f e) using 1
    simp [f]
  rw [shuffled_forward]
  simp_rw [hex]
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hlen := (mem_masks s m).mp hs
  let q := slots s hlen
  let F := fun e : Fin (marks s) ↪ Fin n ↦ maskProduct B s (fun j ↦ X (e j))
  have hp (e : Fin m ↪ Fin n) : positioned B s (f e) = F (q.trans e) := by
    unfold positioned F
    congr 1; funext j
    have hj : place s j < m := hlen ▸ place_lt s j
    simp [f, hj, q, slots]
    rfl
  simp_rw [hp]
  exact average_restrict hmn q F

end
end SquareRootBoundary.Expansion
