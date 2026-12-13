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

private theorem falling_split (n r : ℕ) :
    n.descFactorial (r+2) = n.descFactorial 2 * (n-2).descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show r+1+2 = (r+2)+1 by omega, Nat.descFactorial_succ n, ih,
      Nat.descFactorial_succ (n-2), show n - (r+2) = n-2-r by omega]
    ac_rfl

theorem selection_weight {m n r : ℕ} (hmn : m ≤ n) (hr : r + 2 ≤ m) :
    (n.descFactorial (r+2) : ℝ)⁻¹ * ((r+1).factorial : ℝ) *
      ((m-2).choose r : ℝ) * ((n : ℝ) * (n-1)) ≤
    (r+1 : ℝ) * ((m : ℝ) / n) ^ r := by
  have h := falling_ratio hmn hr
  have hn : 2 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdf : (0 : ℝ) < (n-2).descFactorial r := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : r ≤ n-2)
  have htwo : (n.descFactorial 2 : ℝ) = n * (n-1 : ℝ) := by
    simp [Nat.descFactorial_succ, Nat.cast_sub (by omega : 1 ≤ n), mul_comm]
  have hfac : ((r+1).factorial : ℝ) * ((m-2).choose r : ℝ) =
      (r+1 : ℝ) * ((m-2).descFactorial r : ℝ) := by
    rw [Nat.factorial_succ, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  have hbase : (0 : ℝ) < n * (n-1 : ℝ) := mul_pos (by positivity) (by linarith)
  rw [falling_split, Nat.cast_mul, htwo]
  calc
    _ = (r+1 : ℝ) * ((m-2).descFactorial r : ℝ) / ((n-2).descFactorial r : ℝ) := by
      rw [← hfac]; field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
    _ ≤ _ := (div_le_iff₀ hdf).mpr (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ r+1))

/-- The dimension and the step size give geometric decay after the quadratic term. -/
theorem scaled_increment {m n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hΘ : (m : ℝ)^2 * δ^2 / n ≤ 1/9) :
    ((m : ℝ)/n * δ) * Real.sqrt n ≤ 1/3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := by positivity
  have hsq := (div_le_iff₀ hn').mp hΘ
  have hroot : (m : ℝ) * δ ≤ Real.sqrt n / 3 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), hs.le]
  calc
    _ = (m : ℝ) * δ / Real.sqrt n := by
      field_simp; nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
    _ ≤ _ := (div_le_iff₀ hs).mpr (by linarith)

theorem exponent_bound {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x)
    (h : x * Real.sqrt n ≤ 1/3) (r : ℕ) :
    (n : ℝ) ^ (r/2) * x ^ r ≤ (1/3 : ℝ)^r := by
  have hs : (1 : ℝ) ≤ Real.sqrt n := (Real.one_le_sqrt).mpr (by exact_mod_cast hn)
  have ht : (n : ℝ) ^ (r/2) ≤ (Real.sqrt n)^r := by
    calc
      _ = ((Real.sqrt n)^2)^(r/2) := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hs (by omega)
  calc
    _ ≤ (Real.sqrt n)^r * x^r := mul_le_mul_of_nonneg_right ht (pow_nonneg hx _)
    _ = (x * Real.sqrt n)^r := by rw [mul_pow, mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hx (Real.sqrt_nonneg _)) h _

end
end SquareRootBoundary.Expansion
