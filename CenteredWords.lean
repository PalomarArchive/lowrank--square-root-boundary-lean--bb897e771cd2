module

public import DistinctExpansion

/-! # Cancellation of centered labels in an ordered word -/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators
open Function Equiv
noncomputable section

/-- Summing a centered slot over unused labels equals minus its sum over used labels.
Every summand on the right merges this slot with another slot. -/
theorem merge_centered {α : Type} [Fintype α] {n : ℕ}
    {E : Type*} [AddCommGroup E] (F : (Option α → Fin n) → E)
    (hF : ∀ e : α ↪ Fin n, ∑ y, F (Option.elim' y e) = 0) :
    (∑ e : Option α ↪ Fin n, F e) =
      -∑ j : α, ∑ e : α ↪ Fin n, F (Option.elim' (e j) e) := by
  classical
  let q := Embedding.optionEmbeddingEquiv α (Fin n)
  rw [← q.symm.sum_comp (fun e ↦ F e), Fintype.sum_sigma, Finset.sum_comm,
      ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  let G := fun y ↦ F (Option.elim' y e)
  change (∑ y : ↥(Set.range e)ᶜ, G y) = -(∑ j, G (e j))
  have hs := Fintype.sum_subtype_add_sum_subtype (fun y ↦ y ∈ Set.range e) G
  have hr : (∑ j, G (e j)) = ∑ y : {y : Fin n // y ∈ Set.range e}, G y :=
    Fintype.sum_equiv (Equiv.ofInjective e e.injective) _ _ (by intro j; rfl)
  rw [hr]
  have hF' : (∑ y, G y) = 0 := hF e
  have hzero := hs.trans hF'
  convert! eq_neg_of_add_eq_zero_right hzero using 2
  congr 2
  subsingleton

/-- A surjective labeling with more than half as many labels as positions has a singleton. -/
theorem exists_singleton {α : Type} [Fintype α] {k : ℕ} (p : Fin k → α)
    (hsur : Surjective p) (h : k < 2 * Fintype.card α) :
    ∃ b : α, ∃ j : Fin k, ∀ t, p t = b ↔ t = j := by
  classical
  by_contra! hn
  have hc (b : α) : 2 ≤ Fintype.card {t : Fin k // p t = b} := by
    obtain ⟨j, hj⟩ := hsur b
    obtain ⟨t, ht⟩ := hn b j
    rcases ht with ⟨htb, htj⟩ | ⟨hn, rfl⟩
    · exact Fintype.one_lt_card_iff.mpr ⟨⟨t, htb⟩, ⟨j, hj⟩, fun he ↦ htj (congrArg Subtype.val he)⟩
    · exact (hn hj).elim
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv p)
  rw [Fintype.card_sigma, Fintype.card_fin] at he
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ hc b)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hb
  omega

/-- For a centered function of `k` labels it suffices to control identifications with at
most half as many free labels. The factorial bounds all branches of the successive merges. -/
theorem bound_by_small_patterns {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {E : Type*} [NormedAddCommGroup E] (W : (Fin k → Fin n) → E)
    (hcent : ∀ j f, ∑ a, W (update f j a) = 0) {T : ℝ} (hT : 0 ≤ T)
    (hsmall : ∀ (α : Type) [Fintype α] (p : Fin k → α), Surjective p → 2 * Fintype.card α ≤ k →
      ‖∑ e : α ↪ Fin n, W (e ∘ p)‖ ≤ T)
    (α : Type) [Fintype α] (p : Fin k → α) (hp : Surjective p) :
    ‖∑ e : α ↪ Fin n, W (e ∘ p)‖ ≤ ((Fintype.card α - 1).factorial : ℝ) * T := by
  classical
  generalize hcard : Fintype.card α = l
  induction l using Nat.strong_induction_on generalizing α with
  | h l ih =>
    by_cases h : 2 * Fintype.card α ≤ k
    · apply (hsmall α p hp h).trans
      exact le_mul_of_one_le_left hT (by exact_mod_cast Nat.factorial_pos (l - 1))
    obtain ⟨b, j, singleton⟩ := exists_singleton p hp (lt_of_not_ge h)
    let β := {x : α // x ≠ b}
    let q := Equiv.optionSubtypeNe b
    let shape := fun t ↦ q.symm (p t)
    let F := fun g : Option β → Fin n ↦ W (g ∘ shape)
    let z : Fin n := ⟨0, hn⟩
    have hnone (t) : shape t = none ↔ t = j := by
      change q.symm (p t) = none ↔ _
      rw [Equiv.symm_apply_eq]; exact singleton t
    have hF (e : β ↪ Fin n) : ∑ y, F (Option.elim' y e) = 0 := by
      let g := Option.elim' z e ∘ shape
      have hfun (y : Fin n) : Option.elim' y e ∘ shape = update g j y := by
        funext t
        by_cases ht : t = j
        · subst t; simp [(hnone j).mpr rfl]
        · rw [update_of_ne ht]
          cases hq : shape t with
          | none => exact (ht ((hnone t).mp hq)).elim
          | some v => simp [g, Function.comp_def, hq]
      simpa only [F, hfun] using hcent j g
    have hsum : (∑ e : α ↪ Fin n, W (e ∘ p)) = ∑ e : Option β ↪ Fin n, F e := by
      apply Fintype.sum_equiv (q.symm.embeddingCongr (Equiv.refl (Fin n)))
      intro e; apply congrArg W; funext t
      change e (p t) = e (q (q.symm (p t))); rw [q.apply_symm_apply]
    have hβ : Fintype.card β + 1 = l := by
      rw [← Fintype.card_option, ← hcard]; exact Fintype.card_congr q
    have hβp : 0 < Fintype.card β := by omega
    let merged := fun (r : β) t ↦ (shape t).getD r
    have hmerged (r : β) : Surjective (merged r) := by
      intro y; obtain ⟨t, ht⟩ := hp y.val
      refine ⟨t, ?_⟩
      have heq : shape t = some y := by
        change q.symm (p t) = some y
        rw [Equiv.symm_apply_eq, ht]; rfl
      simp [merged, heq]
    have hmerge (r : β) (e : β ↪ Fin n) : F (Option.elim' (e r) e) = W (e ∘ merged r) := by
      apply congrArg W; funext t
      change Option.elim' (e r) e (shape t) = e ((shape t).getD r)
      cases shape t <;> rfl
    rw [hsum, merge_centered F hF, norm_neg]
    simp_rw [hmerge]
    calc
      _ ≤ ∑ r : β, ‖∑ e : β ↪ Fin n, W (e ∘ merged r)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : β, ((Fintype.card β - 1).factorial : ℝ) * T :=
        Finset.sum_le_sum fun r _ ↦ ih _ (by omega) β (merged r) (hmerged r) rfl
      _ = _ := by
        have heq : l - 1 = (Fintype.card β - 1) + 1 := by omega
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, heq, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hr : ((Fintype.card β - 1 : ℕ) : ℝ) + 1 = Fintype.card β := by
          exact_mod_cast (show Fintype.card β - 1 + 1 = _ by omega)
        rw [hr, mul_assoc]

private theorem mark_sum_le {α : Type} [Fintype α] {n : ℕ} (a : α) (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i) : (∑ e : α ↪ Fin n, g (e a)) ≤
      (n : ℝ) ^ (Fintype.card α - 1) * ∑ i, g i := by
  classical
  let e : (α ↪ Fin n) ↪ (α → Fin n) := ⟨fun f ↦ f, DFunLike.coe_injective⟩
  have hs : (∑ f : α ↪ Fin n, g (f a)) ≤ ∑ f : α → Fin n, g (f a) := by
    calc
      _ = ∑ f ∈ Finset.univ.map e, g (f a) := by rw [Finset.sum_map]; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun f _ _ ↦ hg (f a))
  apply hs.trans_eq
  let q := Equiv.funSplitAt a (Fin n)
  have hc := Fintype.card_congr (Equiv.optionSubtypeNe a)
  rw [Fintype.card_option] at hc
  have hc' : Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by omega
  calc
    _ = ∑ p : Fin n × ({j : α // j ≠ a} → Fin n), g p.1 :=
      Fintype.sum_equiv q _ _ (by intro f; rfl)
    _ = _ := by simp [Fintype.sum_prod_type, hc', ← Finset.mul_sum]

/-- An endpoint bound on each word controls its full centered distinct-label sum.
The estimate keeps the sums of the two endpoint energies instead of paying a worst-case norm. -/
theorem centered_endpoint_sum {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {E : Type*} [NormedAddCommGroup E] (W : (Fin k → Fin n) → E)
    (hcent : ∀ j f, ∑ a, W (update f j a) = 0) (u v : Fin k)
    (L R : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i)
    (hword : ∀ f, ‖W f‖ ≤ (L (f u) + R (f v)) / 2) :
    ‖∑ e : Fin k ↪ Fin n, W e‖ ≤ ((k - 1).factorial : ℝ) *
      ((n : ℝ) ^ (k / 2 - 1) * ((∑ i, L i) + ∑ i, R i) / 2) := by
  classical
  let T := (n : ℝ) ^ (k / 2 - 1) * ((∑ i, L i) + ∑ i, R i) / 2
  have hposL : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ ↦ hL i
  have hposR : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ ↦ hR i
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsmall (α : Type) [Fintype α] (p : Fin k → α) (_ : Surjective p)
      (hl : 2 * Fintype.card α ≤ k) : ‖∑ e : α ↪ Fin n, W (e ∘ p)‖ ≤ T := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (n : ℝ) ^ (Fintype.card α - 1) ≤ (n : ℝ) ^ (k/2 - 1) :=
      pow_le_pow_right₀ hn' (by omega)
    have hleft := (mark_sum_le (p u) L hL).trans (mul_le_mul_of_nonneg_right hp hposL)
    have hright := (mark_sum_le (p v) R hR).trans (mul_le_mul_of_nonneg_right hp hposR)
    calc
      _ ≤ ∑ e : α ↪ Fin n, ‖W (e ∘ p)‖ := norm_sum_le _ _
      _ ≤ ∑ e : α ↪ Fin n, (L (e (p u)) + R (e (p v))) / 2 :=
        Finset.sum_le_sum (fun e _ ↦ hword (e ∘ p))
      _ ≤ T := by rw [← Finset.sum_div, Finset.sum_add_distrib]; dsimp [T]; nlinarith
  simpa [T] using bound_by_small_patterns hk hn W hcent hT hsmall (Fin k) id surjective_id

end
end SquareRootBoundary.Expansion
