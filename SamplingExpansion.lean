module

public import DistinctExpansion
public import Mathlib.Logic.Equiv.Fintype

/-! # Marginals of an ordered sample without replacement -/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators
open Function Equiv
noncomputable section

/-- Every ordered restriction of a uniform injection has the uniform law on injections. -/
theorem average_restrict {k m n : ℕ} (hmn : m ≤ n) (s : Fin k ↪ Fin m)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (F : (Fin k ↪ Fin n) → V) :
    (Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ • ∑ e : Fin m ↪ Fin n, F (s.trans e) =
    (Fintype.card (Fin k ↪ Fin n) : ℝ)⁻¹ • ∑ g : Fin k ↪ Fin n, F g := by
  classical
  let restrict := fun e : Fin m ↪ Fin n ↦ s.trans e
  let fiber := fun g ↦ {e : Fin m ↪ Fin n // restrict e = g}
  let g₀ := restrict (Fin.castLEEmb hmn)
  let C := Fintype.card (fiber g₀)
  have hc (g : Fin k ↪ Fin n) : Fintype.card (fiber g) = C := by
    obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair g g₀ g.injective g₀.injective
    let e := (Equiv.refl (Fin m)).embeddingCongr σ
    apply Fintype.card_congr (e.subtypeEquiv _)
    intro f
    change s.trans f = g ↔ s.trans (e f) = g₀
    constructor
    · intro he; apply DFunLike.ext; intro j
      change σ (f (s j)) = g₀ j
      exact (congrArg σ (DFunLike.congr_fun he j)).trans (hσ j)
    · intro he; apply DFunLike.ext; intro j
      apply σ.injective
      exact (DFunLike.congr_fun he j).trans (hσ j).symm
  have hC : 0 < C := by
    let : Nonempty (fiber g₀) := ⟨⟨Fin.castLEEmb hmn, rfl⟩⟩
    exact Fintype.card_pos
  have hC' : (C : ℝ) ≠ 0 := by positivity
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv restrict)
  rw [Fintype.card_sigma] at hcard
  change (∑ g, Fintype.card (fiber g)) = Fintype.card (Fin m ↪ Fin n) at hcard
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcard
  have hsum : (∑ f, F (restrict f)) = (C : ℝ) • ∑ g, F g := by
    rw [← (Equiv.sigmaFiberEquiv restrict).sum_comp, Fintype.sum_sigma]
    change (∑ g, ∑ f : fiber g, F (restrict f.1)) = _
    have he (g) (f : fiber g) : restrict f.1 = g := f.2
    simp only [he, Finset.sum_const, Finset.card_univ, hc,
      ← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
  change _ • (∑ f, F (restrict f)) = _
  rw [hsum, ← hcard, Nat.cast_mul, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_comm, ← mul_assoc, mul_inv_cancel₀ hC', one_mul]
  norm_cast

end
end SquareRootBoundary.Expansion
