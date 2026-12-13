module

public import SamplingMeans

/-! # Summability of the higher centered degrees at the manuscript learning rate -/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators
noncomputable section

/-- Comparing normalized falling factorials recovers the factor `(m/n)^r` in (34). -/
theorem falling_ratio {m n r : ℕ} (hmn : m ≤ n) (hr : r + 2 ≤ m) :
    ((m - 2).descFactorial r : ℝ) ≤
      ((m : ℝ) / n) ^ r * ((n - 2).descFactorial r : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  induction r with
  | zero => simp
  | succ r ih =>
    have h := ih (by omega)
    have hsub : (m - 2 - r : ℝ) ≤ ((m : ℝ) / n) * (n - 2 - r : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn]
      have hd : (0 : ℝ) ≤ n - m := sub_nonneg.mpr (by exact_mod_cast hmn)
      nlinarith [mul_nonneg hd (by positivity : 0 ≤ (r : ℝ) + 2)]
    simp only [Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : r ≤ m - 2), Nat.cast_sub (by omega : r ≤ n - 2),
      Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    calc
      _ ≤ (((m : ℝ)/n) * (n - 2 - r)) *
          (((m : ℝ)/n) ^ r * ((n - 2).descFactorial r : ℝ)) :=
        mul_le_mul hsub h (Nat.cast_nonneg _) (by
          apply mul_nonneg (by positivity); exact_mod_cast (show 0 ≤ (n : ℝ) - 2 - r by
            have : ((r+2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show r+2 ≤ n by omega)
            push_cast at this; linarith))
      _ = _ := by ring

/-- Beyond the cubic term a geometric series with a linear prefactor costs at most `7/12`. -/
theorem higher_tail (l : ℕ) :
    (∑ r ∈ Finset.range l, ((r : ℝ) + 3) * (1/3 : ℝ) ^ (r+2)) ≤ 7/12 := by
  let f (r : ℕ) := (2 * (r : ℝ) + 7) / 12 * (1/3 : ℝ) ^ r
  have hs (r : ℕ) : ((r : ℝ) + 3) * (1/3 : ℝ) ^ (r+2) = f r - f (r+1) := by
    dsimp [f]; push_cast; ring
  simp_rw [hs]
  have ht : (∑ r ∈ Finset.range l, (f r - f (r+1))) = f 0 - f l := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ, ih]; abel
  rw [ht]
  have hf : 0 ≤ f l := by dsimp [f]; positivity
  have hz : f 0 = 7 / 12 := by norm_num [f]
  linarith

/-- The odd cubic term retains an extra factor `1/√n`, giving a strict relative bound. -/
theorem degree_budget {n : ℕ} (hn : 3 ≤ n) (l : ℕ) :
    2 / (3 * Real.sqrt n) +
      (∑ r ∈ Finset.range l, ((r : ℝ) + 3) * (1/3 : ℝ) ^ (r+2)) ≤ 59/60 := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (5/3 : ℝ) ≤ Real.sqrt n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]
  have h3 : 2 / (3 * Real.sqrt n) ≤ 2 / 5 := by
    apply (div_le_iff₀ (by positivity)).mpr; linarith
  linarith [higher_tail l]

end
end SquareRootBoundary.Expansion
