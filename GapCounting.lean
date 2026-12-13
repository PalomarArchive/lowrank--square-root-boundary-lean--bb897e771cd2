module

public import MarkedExpansion

/-! # Counting marked positions and their first two gaps -/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators
noncomputable section

def ofDegree (m k : ℕ) := (masks m).filter fun s ↦ marks s = k

@[simp] theorem mem_ofDegree (s : List Bool) (m k : ℕ) :
    s ∈ ofDegree m k ↔ s.length = m ∧ marks s = k := by simp [ofDegree]

theorem sum_by_degree {V : Type*} [AddCommMonoid V] (F : List Bool → V) (m : ℕ) :
    (∑ s ∈ masks m, F s) = ∑ k ∈ Finset.range (m+1), ∑ s ∈ ofDegree m k, F s := by
  simp only [ofDegree, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have h := (marks_le_length s).trans_eq ((mem_masks s m).mp hs)
  rw [marks_eq_count] at h
  simp [h]

theorem ofDegree_succ (m k : ℕ) :
    ofDegree (m+1) (k+1) =
      (ofDegree m (k+1)).map (consEmb false) ∪ (ofDegree m k).map (consEmb true) := by
  ext s
  cases s with
  | nil => simp
  | cons b t => cases b <;> simp [marks]

theorem ofDegree_zero (m : ℕ) : ofDegree m 0 = {List.replicate m false} := by
  ext s
  induction s generalizing m with
  | nil => cases m <;> simp [marks, List.replicate_succ]
  | cons b s ih =>
    cases m with
    | zero => simp
    | succ m =>
      cases b with
      | true => simp [marks, List.replicate_succ]
      | false => simpa [marks, List.replicate_succ] using ih m

theorem ofDegree_empty (m k : ℕ) (h : m < k) : ofDegree m k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs; obtain ⟨hs, hk⟩ := (mem_ofDegree s m k).mp hs
  have := marks_le_length s
  omega

private theorem degree_disjoint (m i j : ℕ) :
    Disjoint ((ofDegree m i).map (consEmb false)) ((ofDegree m j).map (consEmb true)) := by
  apply Finset.disjoint_left.mpr; rintro x hx hy
  rcases Finset.mem_map.mp hx with ⟨s, _, rfl⟩
  simp at hy

theorem degree_card (m k : ℕ) : (ofDegree m k).card = m.choose k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [ofDegree_zero]
    | succ k => simp [ofDegree_empty]
  | succ m ih =>
    cases k with
    | zero => simp [ofDegree_zero]
    | succ k =>
      rw [ofDegree_succ, Finset.card_union_of_disjoint (degree_disjoint ..)]
      simp [ih, Nat.choose_succ_succ, add_comm]

/-- Enumerate a nonempty choice of marked positions by the number of leading unmarked slots. -/
theorem sum_first_gap {V : Type*} [AddCommMonoid V] (m k : ℕ) (F : List Bool → V) :
    (∑ s ∈ ofDegree m (k+1), F s) =
      ∑ a ∈ Finset.range m, ∑ t ∈ ofDegree (m-1-a) k, F (List.replicate a false ++ true :: t) := by
  induction m generalizing F with
  | zero => simp [ofDegree_empty]
  | succ m ih =>
    rw [ofDegree_succ, Finset.sum_union (degree_disjoint ..), Finset.sum_map, Finset.sum_map,
      Finset.sum_range_succ']
    simp only [consEmb_apply, List.replicate_zero, List.nil_append,
      Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    rw [ih]
    apply Finset.sum_congr rfl
    intro a _
    have he : m - 1 - a = m - (a+1) := by omega
    simp [he, List.replicate_succ]

theorem reverse_mem (m k : ℕ) (s : List Bool) :
    s.reverse ∈ ofDegree m k ↔ s ∈ ofDegree m k := by simp

theorem sum_reverse {V : Type*} [AddCommMonoid V] (m k : ℕ) (F : List Bool → V) :
    (∑ s ∈ ofDegree m k, F s.reverse) = ∑ s ∈ ofDegree m k, F s := by
  classical
  exact Finset.sum_bij' (fun s _ ↦ s.reverse) (fun s _ ↦ s.reverse)
    (fun s h ↦ (reverse_mem ..).mpr h) (fun s h ↦ (reverse_mem ..).mpr h)
    (fun s _ ↦ List.reverse_reverse s) (fun s _ ↦ List.reverse_reverse s) (fun _ _ ↦ rfl)

/-- Two marked positions enumerate exactly the three gaps used for the quadratic energy. -/
theorem sum_gap_pairs {V : Type*} [AddCommMonoid V] (m : ℕ) (F : ℕ → ℕ → ℕ → V) :
    (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range (m-1-a), F a b (m-2-a-b)) =
    ∑ t ∈ Finset.range (m-1), ∑ p ∈ Finset.antidiagonal t, F p.1 (m-2-t) p.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun w _ ↦ ⟨m-2-w.2, (w.1, m-2-w.1-w.2)⟩)
    (fun w _ ↦ ⟨w.2.1, m-2-w.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h ⊢
    constructor <;> omega
  · rintro ⟨t,a,c⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h ⊢
    constructor <;> omega
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    have hb : m - 2 - (m - 2 - b) = b := by omega
    simp [hb]
  · rintro ⟨t,a,c⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h
    have ht : m - 2 - (m - 2 - t) = t := by omega
    have hc : m - 2 - a - (m - 2 - t) = c := by omega
    simp [ht,hc]
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    have he : m-2-(m-2-b) = b := by omega
    simp [he]

end
end SquareRootBoundary.Expansion
