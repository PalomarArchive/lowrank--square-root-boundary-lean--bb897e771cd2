module

public import SamplingMeans
public import Mathlib.GroupTheory.Perm.Sign

/-! # Distinct-label sums via permutation cycles

Grouping each permutation by its cycle supports gives the partition formula in Lemma 2.1.
The identity holds for arbitrary matrix words with the factors in their original order.
-/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section
open Function Equiv

/-- The sign of a permutation, viewed as a real coefficient. -/
def cycleSign {k : ℕ} (p : Perm (Fin k)) : ℝ := ((Perm.sign p : ℤˣ) : ℤ)

/-- A labeling is constant on every cycle of a permutation. -/
def compatible {k n : ℕ} (p : Perm (Fin k)) (f : Fin k → Fin n) : Prop :=
  ∀ j, f (p j) = f j

instance {k n : ℕ} (p : Perm (Fin k)) (f : Fin k → Fin n) : Decidable (compatible p f) :=
  inferInstanceAs (Decidable (∀ j, f (p j) = f j))

/-- The signed sum over permutations stabilizing a labeling detects injectivity. -/
theorem sign_indicator {k n : ℕ} (f : Fin k → Fin n) :
    (∑ p : Perm (Fin k), if compatible p f then cycleSign p else 0) =
    if Injective f then 1 else 0 := by
  classical
  by_cases h : Injective f
  · have hc (p : Perm (Fin k)) : compatible p f ↔ p = 1 := by
      constructor
      · intro hp; apply Equiv.ext; intro j; exact h (hp j)
      · rintro rfl j; rfl
    simp [h, hc, cycleSign]
  · obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp h
    let s : Perm (Fin k) := swap i j
    have hswap (l : Fin k) : f (s l) = f l := by
      by_cases hi : l = i
      · subst l; simpa [s] using heq.symm
      by_cases hj : l = j
      · subst l; simpa [s] using heq
      simp [s, swap_apply_of_ne_of_ne hi hj]
    have hc (p : Perm (Fin k)) : compatible (s * p) f ↔ compatible p f := by
      simp only [compatible, Perm.mul_apply, hswap]
    have hs (p : Perm (Fin k)) : cycleSign (s * p) = -cycleSign p := by
      simp [s, cycleSign, Perm.sign_swap hij]
    let g := fun p : Perm (Fin k) ↦ if compatible p f then cycleSign p else 0
    have hg (p) : g (s * p) = -g p := by
      by_cases hv : compatible p f
      · simp [g, hv, (hc p).mpr hv, hs]
      · have hv' : ¬compatible (s * p) f := fun h' ↦ hv ((hc p).mp h')
        simp [g, hv, hv']
    have hp := Fintype.sum_equiv (Equiv.mulLeft s) (fun p ↦ g (s * p)) g (by intro p; rfl)
    change (∑ p, g (s * p)) = ∑ p, g p at hp
    simp_rw [hg] at hp
    rw [Finset.sum_neg_distrib] at hp
    simp only [h, ↓reduceIte]
    change (∑ p, g p) = 0
    linarith

/-- Equation (20), written as the signed permutation sieve before grouping cycle supports. -/
theorem distinct_sum {k n d : ℕ} (W : (Fin k → Fin n) → Mat d) :
    (∑ f : Fin k ↪ Fin n, W f) =
    ∑ p : Perm (Fin k), cycleSign p • ∑ f : Fin k → Fin n, if compatible p f then W f else 0 := by
  classical
  let e : (Fin k ↪ Fin n) ≃ {f : Fin k → Fin n // Injective f} :=
    { toFun := fun a ↦ ⟨a, a.injective⟩
      invFun := fun a ↦ ⟨a.val, a.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = ∑ f : {f : Fin k → Fin n // Injective f}, W f.val :=
      Fintype.sum_equiv e _ _ (by intro i; rfl)
    _ = ∑ f : Fin k → Fin n, if Injective f then W f else 0 := by
      rw [← Finset.sum_filter]; exact (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _).symm
    _ = ∑ f : Fin k → Fin n, (∑ p : Perm (Fin k),
          if compatible p f then cycleSign p else 0) • W f := by
      apply Finset.sum_congr rfl; intro f _
      rw [sign_indicator]; split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro f _
      split_ifs <;> simp

/-- Changing the label of a fixed point has no effect on the cycle constraints. -/
theorem compatible_update {k n : ℕ} (p : Perm (Fin k)) {j : Fin k} (hj : p j = j)
    (f : Fin k → Fin n) (a : Fin n) :
    compatible p (update f j a) ↔ compatible p f := by
  have h (q : Fin k) (hq : q ≠ j) : p q ≠ j := by
    intro heq; exact hq (p.injective (heq.trans hj.symm))
  constructor <;> intro hc q <;> by_cases hq : q = j
  · subst q; rw [hj]
  · simpa only [update_of_ne (h q hq), update_of_ne hq] using hc q
  · subst q; rw [hj]
  · simpa only [update_of_ne (h q hq), update_of_ne hq] using hc q

/-- For a centered multilinear word, each singleton cycle contributes zero. -/
theorem singleton_sum_zero {k n d : ℕ} (p : Perm (Fin k)) {j : Fin k} (hj : p j = j)
    (W : (Fin k → Fin n) → Mat d) (hW : ∀ f, ∑ a, W (update f j a) = 0) :
    (∑ f : Fin k → Fin n, if compatible p f then W f else 0) = 0 := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl hn =>
    let : IsEmpty (Fin k → Fin n) := ⟨fun f ↦ hn.false (f j)⟩
    simp
  | inr hn =>
    let z := Classical.choice hn
    let e := Equiv.funSplitAt j (Fin n)
    let F := fun f ↦ if compatible p f then W f else 0
    change (∑ f, F f) = 0
    rw [← e.symm.sum_comp F, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero; intro g _
    let f := e.symm (z, g)
    have heq (a : Fin n) : e.symm (a, g) = update f j a := by
      funext t
      by_cases ht : t = j
      · subst t; simp [e]
      · simp [e, f, Equiv.funSplitAt, Equiv.piSplitAt, ht]
    simp_rw [heq]
    by_cases hc : compatible p f
    · simpa only [F, compatible_update p hj, hc, ↓reduceIte] using hW f
    · simp only [F, compatible_update p hj, hc, ↓reduceIte, Finset.sum_const_zero]

/-- A position occupied once by a centered matrix factor satisfies the zero-sum hypothesis. -/
theorem centered_position {k n d : ℕ} (W : (Fin k → Fin n) → Mat d) {X : Fin n → Mat d}
    (j : Fin k) (hs : ∑ a, X a = 0)
    (hw : ∀ f, ∃ L R : Mat d, ∀ a, W (update f j a) = L * X a * R) :
    ∀ f, ∑ a, W (update f j a) = 0 := by
  intro f
  obtain ⟨L, R, h⟩ := hw f
  simp only [h, ← Finset.sum_mul, ← Finset.mul_sum, hs, mul_zero, zero_mul]

end
end SquareRootBoundary.Expansion
