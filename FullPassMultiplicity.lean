module

public import FullPassCycles
public import Mathlib.Algebra.MvPolynomial.Coeff

/-! # Counting ordered words of fixed multiplicities -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Finset
open scoped BigOperators
noncomputable section

/-- The number of positions of an ordered word carrying each label. -/
def occupancy {k n : ℕ} (f : Fin k → Fin n) : Fin n →₀ ℕ :=
  ∑ j, Finsupp.single (f j) 1

theorem occupancy_count {n k : ℕ} (f : Fin k → Fin n) (i : Fin n) :
    occupancy f i = (List.ofFn f).count i := by
  induction k with
  | zero => simp [occupancy]
  | succ k ih =>
    simp only [occupancy, Fin.sum_univ_succ, Finsupp.add_apply, List.ofFn_succ, List.count_cons]
    change Finsupp.single (f 0) 1 i + occupancy (fun j ↦ f j.succ) i = _
    rw [ih]
    by_cases h : f 0 = i <;> simp [h, Nat.add_comm]

theorem occupancy_sum {n k : ℕ} (f : Fin k → Fin n) : (∑ i, occupancy f i) = k := by
  simp only [occupancy, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

/-- The multinomial counts the full fiber, including words using none of some labels. -/
theorem card_occupancy {k n : ℕ} (c : Fin n →₀ ℕ) :
    (Finset.univ.filter (fun f : Fin k → Fin n ↦ occupancy f = c)).card =
      if ∑ i, c i = k then c.multinomial else 0 := by
  classical
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) c k
  rw [Finset.sum_pow'] at h
  simp only [Fintype.piFinset_univ, MvPolynomial.coeff_sum] at h
  have hw (f : Fin k → Fin n) :
      (∏ j, MvPolynomial.X (f j) : MvPolynomial (Fin n) ℕ) =
        MvPolynomial.monomial (occupancy f) 1 :=
    (MvPolynomial.monomial_sum_one _ (fun j ↦ Finsupp.single (f j) 1)).symm
  simp_rw [hw, MvPolynomial.coeff_monomial] at h
  rw [Finsupp.sum_of_support_subset c (Finset.subset_univ _) _ (by simp)] at h
  simpa only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Nat.cast_id] using h

/-- The reciprocal of the ordering multiplicity cancels the multinomial in a fixed degree. -/
theorem occupancy_factorial {k n : ℕ} (c : Fin n →₀ ℕ) (hc : ∑ i, c i = k) :
    (Finset.univ.filter (fun f : Fin k → Fin n ↦ occupancy f = c)).card *
      (∏ i, (c i).factorial) = k.factorial := by
  rw [card_occupancy, ite_eq_left hc, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),
    mul_comm, Nat.multinomial_spec, hc]

/-- Sum over multiplicities with a common cutoff N for all degrees. -/
theorem sum_by_occupancy {n k N : ℕ} (hk : k ≤ N) (w : (Fin n → ℕ) → ℝ) :
    (∑ f : Fin k → Fin n, (∏ i, ((occupancy f i).factorial : ℝ)) * w (occupancy f)) /
      k.factorial =
    ∑ b : Fin n → Fin (N+1), if ∑ i, (b i : ℕ) = k then w (fun i ↦ (b i : ℕ)) else 0 := by
  classical
  let bnd (f : Fin k → Fin n) (i : Fin n) : Fin (N+1) :=
    ⟨occupancy f i, Nat.lt_succ_of_le ((occupancy_count f i ▸ (List.count_le_length)).trans (by simpa using hk))⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := bnd)
    (fun f _ ↦ Finset.mem_univ (bnd f)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  let c := Finsupp.equivFunOnFinite.symm (fun i ↦ (b i : ℕ))
  have he (f : Fin k → Fin n) : bnd f = b ↔ occupancy f = c := by
    constructor
    · intro h
      ext i
      exact congrArg Fin.val (congrFun h i)
    · intro h
      ext i
      exact DFunLike.congr_fun h i
  have hfilter : Finset.univ.filter (fun f : Fin k → Fin n ↦ bnd f = b) =
      Finset.univ.filter (fun f : Fin k → Fin n ↦ occupancy f = c) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he]
  rw [hfilter]
  have hs : (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n ↦ occupancy f = c),
      (∏ i, ((occupancy f i).factorial : ℝ)) * w (occupancy f)) =
    ((Finset.univ.filter (fun f : Fin k → Fin n ↦ occupancy f = c)).card : ℝ) *
       ((∏ i, ((c i).factorial : ℝ)) * w c) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  rw [hs]
  split_ifs with hb
  · have hh := occupancy_factorial c hb
    have hr : (((Finset.univ.filter (fun f : Fin k → Fin n ↦ occupancy f = c)).card : ℝ) *
        (∏ i, ((c i).factorial : ℝ))) = k.factorial := by exact_mod_cast hh
    rw [← mul_assoc, hr, mul_div_cancel_left₀ _ (by positivity)]
    rfl
  · have hbc : ¬ ∑ i, c i = k := hb
    rw [card_occupancy, ite_eq_right hbc]
    simp

end
end SquareRootBoundary.FullPass
