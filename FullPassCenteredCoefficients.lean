module

public import FullPassCycles
public import FullPassGaussian

/-! # Centered scalar coefficients for the full-pass shuffle -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open scoped BigOperators
noncomputable section

/-- Moments of the centered one-label functional on a word of centered and raw variables.
Its raw moments in degrees zero, one, and higher are respectively one, one, and zero. -/
private def mixedMoment : ℕ → ℕ → ℝ
  | 0, b => (-1 : ℝ) ^ b * (1 - b)
  | 1, b => (-1 : ℝ) ^ b
  | _ + 2, _ => 0

private theorem mixedMoment_step (a b : ℕ) :
    mixedMoment (a + 1) b = mixedMoment a (b + 1) + mixedMoment a b := by
  rcases a with _ | _ | a <;> simp [mixedMoment, pow_succ]
  ring

private def mixedCoeff {n : ℕ} (u v : List (Fin n)) : ℝ :=
  ∏ i, mixedMoment (u.count i) (v.count i)

private theorem mixedCoeff_step {n : ℕ} (u v : List (Fin n)) (i : Fin n) :
    mixedCoeff (u ++ [i]) v = mixedCoeff u (i :: v) + mixedCoeff u v := by
  classical
  let W := ∏ j ∈ Finset.univ.erase i, mixedMoment (u.count j) (v.count j)
  have hu : (∏ j ∈ Finset.univ.erase i, mixedMoment ((u ++ [i]).count j) (v.count j)) = W :=
    Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1, Ne.symm]
  have hv : (∏ j ∈ Finset.univ.erase i, mixedMoment (u.count j) ((i :: v).count j)) = W :=
    Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1, Ne.symm]
  unfold mixedCoeff
  rw [← Finset.mul_prod_erase _ (fun j ↦ mixedMoment ((u ++ [i]).count j) (v.count j))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ mixedMoment (u.count j) ((i :: v).count j))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ mixedMoment (u.count j) (v.count j)) (Finset.mem_univ i),
    hu, hv, ← add_mul]
  simp [W, mixedMoment_step]

def centeredCoeff {n : ℕ} (l : List (Fin n)) : ℝ :=
  ∏ i, (-1 : ℝ) ^ l.count i * (1 - l.count i)

private def wprod {n d : ℕ} (X : Fin n → Mat d) (l : List (Fin n)) : Mat d :=
  (l.map X).prod

private def hybrid {n d : ℕ} (X : Fin n → Mat d) (a b : ℕ) : Mat d :=
  ∑ f : Fin a → Fin n, ∑ g : Fin b → Fin n,
    mixedCoeff (List.ofFn f) (List.ofFn g) • (wprod X (List.ofFn f) * wprod X (List.ofFn g))

private theorem centered_slot {n d : ℕ} {X : Fin n → Mat d} (hx : ∑ i, X i = 0)
    (u v : List (Fin n)) :
    (∑ i, mixedCoeff (u ++ [i]) v • (wprod X u * X i * wprod X v)) =
      ∑ i, mixedCoeff u (i :: v) • (wprod X u * X i * wprod X v) := by
  simp_rw [mixedCoeff_step, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, hx, mul_zero, zero_mul, smul_zero, add_zero]

private theorem hybrid_step {n d : ℕ} {X : Fin n → Mat d} (hx : ∑ i, X i = 0) (a b : ℕ) :
    hybrid X (a+1) b = hybrid X a (b+1) := by
  classical
  have hs (i : Fin n) (f : Fin a → Fin n) :
      List.ofFn (Fin.snoc f i) = List.ofFn f ++ [i] := by
    rw [List.ofFn_succ']
    simp
  unfold hybrid
  rw [← (Fin.snocEquiv (fun _ : Fin (a+1) ↦ Fin n)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← (Fin.consEquiv (fun _ : Fin (b+1) ↦ Fin n)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : Fin n) (g : Fin b → Fin n) ↦ mixedCoeff (List.ofFn f) (i :: List.ofFn g) • _)]
  apply Finset.sum_congr rfl
  intro g _
  simpa only [wprod, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, mul_assoc] using centered_slot hx (List.ofFn f) (List.ofFn g)

private theorem hybrid_all {n d : ℕ} {X : Fin n → Mat d} (hx : ∑ i, X i = 0) (a b : ℕ) :
    hybrid X a b = hybrid X 0 (a+b) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih => rw [hybrid_step hx, ih, Nat.succ_add, Nat.add_succ]

private theorem mixedCoeff_raw {n : ℕ} (u : List (Fin n)) :
    mixedCoeff u [] = if u.Nodup then 1 else 0 := by
  classical
  have point (i : Fin n) : mixedMoment (u.count i) 0 = if u.count i ≤ 1 then 1 else 0 := by
    rcases u.count i with _ | _ | k <;> simp [mixedMoment]
  simp only [mixedCoeff, List.count_nil, point]
  by_cases hu : u.Nodup
  · simp [hu, List.nodup_iff_count_le_one.mp hu]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt List.nodup_iff_count_le_one.mpr hu)
    rw [ite_eq_right hu]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- For centered noncommuting increments, the distinct-label coefficient can be
summed over all words, with a scalar factor depending only on each label's multiplicity. -/
theorem fullTerm_centered {n d : ℕ} {X : Fin n → Mat d} (hx : ∑ i, X i = 0) (k : ℕ) :
    fullTerm X k = (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → Fin n,
      centeredCoeff (List.ofFn f) • (List.ofFn (fun j ↦ X (f j))).prod := by
  classical
  have hh := hybrid_all hx k 0
  simp only [hybrid, Nat.add_zero, List.ofFn_zero, Finset.univ_unique, Finset.sum_singleton,
    mixedCoeff_raw, List.nodup_ofFn, wprod, List.map_nil, List.prod_nil, one_mul, mul_one,
    List.map_ofFn, ite_smul, one_smul, zero_smul] at hh
  let e : (Fin k ↪ Fin n) ≃ {f : Fin k → Fin n // Function.Injective f} :=
    ⟨fun f ↦ ⟨f, f.injective⟩, fun f ↦ ⟨f.1, f.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  unfold fullTerm
  congr 1
  rw [← Finset.sum_filter] at hh
  rw [Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _] at hh
  change (∑ f : {f : Fin k → Fin n // Function.Injective f}, _) = _ at hh
  simpa only [mixedCoeff, List.count_nil, mixedMoment, centeredCoeff, Function.comp_def] using
    (Fintype.sum_equiv e (fun f ↦ (List.ofFn fun j ↦ X (f j)).prod) _ fun _ ↦ rfl).trans hh

end
end SquareRootBoundary.FullPass
