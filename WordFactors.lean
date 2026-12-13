module

public import MarkedExpansion

/-! # Factoring ordered matrix words at their marked endpoints -/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def leading : List Bool → ℕ
  | false :: s => leading s + 1
  | _ => 0

def afterFirst : List Bool → List Bool
  | false :: s => afterFirst s
  | true :: s => s
  | [] => []

theorem leading_prefix (a : ℕ) (t : List Bool) :
    leading (List.replicate a false ++ true :: t) = a := by
  induction a with
  | zero => rfl
  | succ a ih => simpa only [List.replicate_succ, List.cons_append, leading] using congrArg Nat.succ ih

theorem afterFirst_prefix (a : ℕ) (t : List Bool) :
    afterFirst (List.replicate a false ++ true :: t) = t := by
  induction a with
  | zero => rfl
  | succ a ih => simpa only [List.replicate_succ, List.cons_append, afterFirst] using ih

private theorem split_first (s : List Bool) (h : 0 < marks s) :
    ∃ a t, s = List.replicate a false ++ true :: t := by
  induction s with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons b s ih =>
    cases b with
    | true => exact ⟨0, s, rfl⟩
    | false =>
      obtain ⟨a,t,he⟩ := ih h
      exact ⟨a+1,t,by rw [List.replicate_succ, List.cons_append, ← he]⟩

private theorem all_false (s : List Bool) (h : marks s = 0) : s = List.replicate s.length false := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b with
    | true => exact (Nat.noConfusion h)
    | false => simpa only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] using ih h

private theorem trim_quiet (s : List Bool) (h : 0 < marks s) :
    ∃ a core c, s = List.replicate a false ++ core ++ List.replicate c false ∧
      (∃ t, core = true :: t) ∧ (∃ t, core = t ++ [true]) := by
  induction s with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons e s ih =>
    cases e with
    | false =>
      obtain ⟨a,core,c,hs,hf,hl⟩ := ih h
      exact ⟨a+1,core,c,by simp only [List.replicate_succ, List.cons_append, ← hs],hf,hl⟩
    | true =>
      by_cases hz : marks s = 0
      · exact ⟨0,[true],s.length,by simpa using all_false s hz, ⟨[],rfl⟩, ⟨[],rfl⟩⟩
      · obtain ⟨a,core,c,hs,_,t,ht⟩ := ih (Nat.pos_of_ne_zero hz)
        refine ⟨0,true :: (List.replicate a false ++ core), c, by simp [hs], ⟨_,rfl⟩,
          true :: (List.replicate a false ++ t), ?_⟩
        simp [ht, List.append_assoc]

theorem marks_append (s t : List Bool) : marks (s++t) = marks s + marks t := by
  simp only [marks_eq_count, List.count_append]

theorem marks_zeros (a : ℕ) : marks (List.replicate a false) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simpa only [List.replicate_succ, marks] using ih

/-- A word with at least three marks has two exposed endpoint factors, with at least
one marked factor left in the middle. -/
theorem split_endpoints (s : List Bool) (h : 3 ≤ marks s) :
    ∃ a b core c d,
      s = List.replicate a false ++ [true] ++ List.replicate b false ++ core ++
          List.replicate c false ++ [true] ++ List.replicate d false ∧
      (∃ t, core = true :: t) ∧ (∃ t, core = t ++ [true]) := by
  obtain ⟨a,t,hs⟩ := split_first s (by omega)
  have ht : 2 ≤ marks t := by
    rw [hs, marks_append, marks_zeros] at h
    change 3 ≤ 0 + (marks t + 1) at h
    omega
  obtain ⟨d,u,hr⟩ := split_first t.reverse (by simpa using (show 0 < marks t by omega))
  have ht' := congrArg List.reverse hr
  simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.reverse_replicate] at ht'
  have hu : 0 < marks u.reverse := by
    rw [ht'] at ht
    simp only [marks_append, marks_zeros, show marks [true] = 1 by rfl] at ht
    omega
  obtain ⟨b,core,c,hu',hf,hl⟩ := trim_quiet u.reverse hu
  exact ⟨a,b,core,c,d,by rw [hs,ht',hu']; simp [List.append_assoc],hf,hl⟩

/-- Matrix word evaluated on an infinite label sequence, ignoring labels after the last mark. -/
def sequenceProduct {R : Type*} [Monoid R] (B : R) : List Bool → (ℕ → R) → R
  | [], _ => 1
  | false :: s, f => B * sequenceProduct B s f
  | true :: s, f => f 0 * sequenceProduct B s (fun j ↦ f (j+1))

theorem maskProduct_sequence {R : Type*} [Monoid R] (B : R) (s : List Bool) (f : ℕ → R) :
    maskProduct B s (fun j ↦ f j.val) = sequenceProduct B s f := by
  induction s generalizing f with
  | nil => rfl
  | cons b s ih =>
    cases b with
    | false => exact congrArg (B * ·) (ih f)
    | true => exact congrArg (f 0 * ·) (ih (fun j ↦ f (j+1)))

theorem sequence_append {R : Type*} [Monoid R] (B : R) (s t : List Bool) (f : ℕ → R) :
    sequenceProduct B (s ++ t) f = sequenceProduct B s f *
      sequenceProduct B t (fun i ↦ f (i + marks s)) := by
  induction s generalizing f with
  | nil => simp [marks,sequenceProduct]
  | cons e s ih =>
    cases e <;> simp only [List.cons_append, sequenceProduct, marks, ih, mul_assoc]
    congr 3

theorem sequence_quiet {R : Type*} [Monoid R] (B : R) (a : ℕ) (f : ℕ → R) :
    sequenceProduct B (List.replicate a false) f = B ^ a := by
  induction a with
  | zero => simp [sequenceProduct]
  | succ a ih => rw [List.replicate_succ, sequenceProduct, ih, pow_succ']

/-- Isolate one marked factor while retaining all other factors in their order. -/
theorem isolate_mark {R α : Type*} [Monoid R] (B : R) (X : α → R) (s : List Bool)
    (j : Fin (marks s)) (f : Fin (marks s) → α) :
    ∃ L R' : R, ∀ a, maskProduct B s (fun i ↦ X (Function.update f j a i)) = L * X a * R' := by
  classical
  induction s with
  | nil => exact Fin.elim0 j
  | cons e s ih =>
    cases e with
    | false =>
      obtain ⟨L,R',hh⟩ := ih j f
      exact ⟨B * L,R',fun a ↦ by simp only [maskProduct, hh, mul_assoc]⟩
    | true =>
      revert j
      refine Fin.cases ?_ (fun t ↦ ?_)
      · refine ⟨1,maskProduct B s (fun i ↦ X (f i.succ)),fun a ↦ ?_⟩
        simp [maskProduct, Function.update_of_ne, Fin.succ_ne_zero]
      · obtain ⟨L,R',hh⟩ := ih t (fun i ↦ f i.succ)
        refine ⟨X (f 0) * L, R', fun a ↦ ?_⟩
        have hfun (i : Fin (marks s)) :
            Function.update f t.succ a i.succ = Function.update (fun i ↦ f i.succ) t a i := by
          by_cases hi : i = t
          · subst i; simp
          · simp [Function.update_of_ne, hi, (show i.succ ≠ t.succ from fun h ↦ hi (Fin.succ_inj.mp h))]
        simp only [maskProduct, Function.update_of_ne (Fin.succ_ne_zero _).symm, hfun, hh, mul_assoc]

/-- An extension used to evaluate a finite tuple with the sequence multiplication rule. -/
def extended {R : Type*} [Zero R] {k : ℕ} (f : Fin k → R) (i : ℕ) : R :=
  if h : i < k then f ⟨i,h⟩ else 0

@[simp] theorem extended_val {R : Type*} [Zero R] {k : ℕ} (f : Fin k → R) (i : Fin k) :
    extended f i = f i := by simp [extended, i.isLt]

theorem product_eq_extended {R : Type*} [MonoidWithZero R] (B : R) (s : List Bool)
    (f : Fin (marks s) → R) : maskProduct B s f = sequenceProduct B s (extended f) := by
  simpa only [extended_val] using maskProduct_sequence B s (extended f)

theorem sequence_norm {d : ℕ} [Nonempty (Fin d)] {B : Mat d} {δ : ℝ}
    (hb : ‖B‖ ≤ 1) (hδ : 0 ≤ δ) (s : List Bool) (f : ℕ → Mat d) (hf : ∀ j, ‖f j‖ ≤ δ) :
    ‖sequenceProduct B s f‖ ≤ δ ^ marks s := by
  induction s generalizing f with
  | nil => simp [sequenceProduct, marks]
  | cons e s ih =>
    cases e with
    | false =>
      exact (norm_mul_le _ _).trans (by simpa using mul_le_mul hb (ih f hf) (norm_nonneg _) zero_le_one)
    | true =>
      exact (norm_mul_le _ _).trans (by
        simpa [marks, pow_succ'] using mul_le_mul (hf 0) (ih (fun i ↦ f (i+1)) (fun i ↦ hf (i+1)))
          (norm_nonneg _) hδ)

end
end SquareRootBoundary.Expansion
