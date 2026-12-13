module

public import FullPassGaussianExpansion
public import FullPassCenteredCoefficients
public import FullPassCollisionMass

/-! # Relative coefficient bounds for centered noncommuting increments -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Equiv Finset Energy
open scoped BigOperators Classical MatrixOrder Matrix.Norms.L2Operator
noncomputable section

private theorem gaussianMoment_norm_le (m : ℕ) : ‖gaussianMoment m‖ ≤ (m.factorial : ℝ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih _ =>
    rw [gaussianMoment_succ_succ, norm_mul, Real.norm_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ k + 1)
    refine h.trans ?_
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    nlinarith [mul_nonneg (by positivity : 0 ≤ (k : ℝ) + 1) (by positivity : 0 ≤ (k.factorial : ℝ)),
      mul_nonneg (by positivity : 0 ≤ (k : ℝ) + 1) (by positivity : 0 ≤ ((k : ℝ)+1) * k.factorial)]

/-- The centered scalar coefficient of a shuffled word. -/
def shuffleCoeff {n : ℕ} (c : Fin n → ℕ) : ℂ :=
  ∏ i, (((-1 : ℝ) ^ c i * (1-c i) : ℝ) : ℂ)

def collisionWeight {n : ℕ} (c : Fin n → ℕ) : ℝ :=
  if longCollision c then ∏ i, ((c i).factorial : ℝ) else 0

theorem collisionWeight_nonneg {n : ℕ} (c : Fin n → ℕ) : 0 ≤ collisionWeight c := by
  unfold collisionWeight
  split_ifs <;> positivity

theorem shuffleCoeff_word {k n : ℕ} (f : Fin k → Fin n) :
    shuffleCoeff (occupancy f) = (centeredCoeff (List.ofFn f) : ℂ) := by
  simp [shuffleCoeff, centeredCoeff, occupancy_count]

theorem coefficient_error_le {n : ℕ} (c : Fin n → ℕ) :
    ‖shuffleCoeff c - gaussianCoeff c‖ ≤ 2 * collisionWeight c := by
  classical
  by_cases hs : ∃ i, c i = 1
  · obtain ⟨i, hi⟩ := hs
    have h0 : shuffleCoeff c = 0 := Finset.prod_eq_zero (mem_univ i) (by simp [hi])
    have hg : gaussianCoeff c = 0 := Finset.prod_eq_zero (mem_univ i) (by simp [hi])
    rw [h0, hg, sub_zero, norm_zero]
    exact mul_nonneg (by norm_num) (collisionWeight_nonneg _)
  · have hns : ∀ i, c i ≠ 1 := not_exists.mp hs
    by_cases hlong : ∃ i, 3 ≤ c i
    · have hb : longCollision c := ⟨hns, hlong⟩
      have hraw (m : ℕ) : ‖(((-1 : ℝ)^m * (1-m) : ℝ) : ℂ)‖ ≤ m.factorial := by
        rw [Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        cases m with
        | zero => simp
        | succ k =>
          rw [Nat.cast_succ, show (1 : ℝ) - ((k : ℝ) + 1) = -k by ring, norm_neg,
            Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (Nat.le_succ k).trans (Nat.self_le_factorial (k+1))
      have hg (m : ℕ) : ‖Complex.I ^ m * (gaussianMoment m : ℂ)‖ ≤ m.factorial := by
        simpa only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real]
          using gaussianMoment_norm_le m
      have hr : ‖shuffleCoeff c‖ ≤ ∏ i, ((c i).factorial : ℝ) :=
        (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hraw (c i)))
      have hg' : ‖gaussianCoeff c‖ ≤ ∏ i, ((c i).factorial : ℝ) :=
        (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hg (c i)))
      rw [collisionWeight, ite_eq_left hb, two_mul]
      exact (norm_sub_le ..).trans (add_le_add hr hg')
    · have hloc (i : Fin n) :
          (((-1 : ℝ) ^ c i * (1-c i) : ℝ) : ℂ) = Complex.I ^ c i * (gaussianMoment (c i) : ℂ) := by
        have hi : c i ≤ 2 := Nat.le_of_lt_succ (lt_of_not_ge (not_exists.mp hlong i))
        have hn := hns i
        interval_cases h : c i <;> norm_num [gaussianMoment_succ_succ, Complex.I_sq] at *
      have hrg : shuffleCoeff c = gaussianCoeff c := Finset.prod_congr rfl (fun i _ ↦ hloc i)
      rw [hrg, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (collisionWeight_nonneg _)

private theorem occupancy_relabel {n k : ℕ} (f : Fin k → Fin n) (e : Perm (Fin n)) (i : Fin n) :
    occupancy (e ∘ f) (e i) = occupancy f i := by
  simp only [occupancy, Finsupp.finsetSum_apply, Finsupp.single_apply, Function.comp_apply,
    e.injective.eq_iff]

theorem collisionWeight_relabel {n k : ℕ} (f : Fin k → Fin n) (e : Perm (Fin n)) :
    collisionWeight (occupancy (e ∘ f)) = collisionWeight (occupancy f) := by
  have hb : longCollision (occupancy (e ∘ f)) ↔ longCollision (occupancy f) := by
    unfold longCollision
    rw [← e.forall_congr_right, ← e.exists_congr_right]
    simp only [occupancy_relabel]
  by_cases h : longCollision (occupancy f)
  · simp only [collisionWeight, ite_eq_left h, ite_eq_left (hb.mpr h)]
    rw [← Equiv.prod_comp e (fun i ↦ ((occupancy (e ∘ f) i).factorial : ℝ))]
    simp only [occupancy_relabel]
  · simp [collisionWeight, h, mt hb.mp h]

/-- All labels have the same marginal in any relabeling-invariant sum. -/
theorem endpoint_marginal {k n : ℕ} [NeZero n] (p : Fin k) (E : Fin n → ℝ)
    (W : (Fin k → Fin n) → ℝ) (invariant : ∀ f (e : Perm (Fin n)), W (e ∘ f) = W f) :
    (n : ℝ) * (∑ f, W f * E (f p)) = (∑ f, W f) * ∑ i, E i := by
  calc
    _ = ∑ _a : Fin n, ∑ f, W f * E (f p) := by simp
    _ = ∑ a : Fin n, ∑ f, W f * E (a + f p) := by
      apply Finset.sum_congr rfl
      intro a _
      let e := Equiv.addLeft a
      let eF := (Equiv.refl (Fin k)).arrowCongr e
      rw [← eF.sum_comp (fun f ↦ W f * E (f p))]
      apply Finset.sum_congr rfl
      intro f _
      exact congrArg (fun t ↦ t * E (a + f p)) (invariant f e)
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.mul_sum]
      exact congrArg (W f * ·) (Equiv.sum_comp (Equiv.addRight (f p)) E)

end
end SquareRootBoundary.FullPass
