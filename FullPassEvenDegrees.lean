module

public import SamplingComparison

/-! # An unconditional full-pass lower bound from even and odd centered degrees -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Energy Expansion Filter Set
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

/-- Retaining the integer part in the exponent of n gives a separate sum for each parity. -/
private theorem parity_sum {n : ℕ} {δ z : ℝ} (hδ : 0 ≤ δ) (hz : 0 ≤ z) (hz1 : z < 1)
    (hnz : n * δ ^ 2 ≤ z) (N : ℕ) :
    (∑ r ∈ Finset.range N, (r + 2 : ℝ) * ((n : ℝ) ^ ((r+1)/2) * δ ^ (r+1))) ≤
      (2 * δ + 3 * z - z ^ 2) / (1 - z) ^ 2 := by
  let f (r : ℕ) := (r + 2 : ℝ) * ((n : ℝ) ^ ((r+1)/2) * δ ^ (r+1))
  let g (s : ℕ) := ((2 * s + 2 : ℝ) * δ + (2 * s + 3) * z) * z ^ s
  have hpair (s : ℕ) : f (2*s) + f (2*s+1) ≤ g s := by
    have hp := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg δ)) hnz s
    have hp' := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg δ)) hnz (s+1)
    have h1 : f (2*s) = (2*s+2 : ℝ) * δ * (n * δ^2)^s := by
      dsimp [f]
      rw [show (2*s+1)/2 = s by omega, pow_succ, pow_mul]
      push_cast
      ring
    have h2 : f (2*s+1) = (2*s+3 : ℝ) * (n * δ^2)^(s+1) := by
      dsimp [f]
      rw [show (2*s+1+1)/2 = s+1 by omega, show 2*s+1+1 = 2*(s+1) by omega, pow_mul]
      push_cast
      ring
    rw [h1, h2]
    dsimp [g]
    have h := add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2*s+2 : ℝ)*δ))
      (mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ (2*s+3 : ℝ)))
    exact h.trans_eq (by rw [pow_succ]; ring)
  have hsum (k : ℕ) : (∑ r ∈ Finset.range (2*k), f r) ≤ ∑ s ∈ Finset.range k, g s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc]
      exact add_le_add ih (hpair k)
  let tail (s : ℕ) := z ^ s * (((2*s+2 : ℝ)*δ + (2*s+3)*z) * (1-z) + 2*z*(δ+z)) / (1-z)^2
  have ht (s : ℕ) : g s = tail s - tail (s+1) := by
    dsimp [g, tail]
    push_cast
    rw [pow_succ]
    field_simp [sub_ne_zero.mpr (ne_of_gt hz1)]
    ring
  have htN : 0 ≤ tail N := by dsimp [tail]; have := sub_nonneg.mpr hz1.le; positivity
  have htel : (∑ s ∈ Finset.range N, g s) = tail 0 - tail N := by
    simp_rw [ht]
    exact Finset.sum_range_sub' tail N
  calc
    _ ≤ ∑ r ∈ Finset.range (2*N), f r := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun r _ _ ↦ by dsimp [f]; positivity)
    _ ≤ _ := hsum N
    _ = tail 0 - tail N := htel
    _ ≤ tail 0 := sub_le_self _ htN
    _ = _ := by simp only [tail, pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]; ring

private theorem norm_full_of_parity {n d : ℕ} [Nonempty (Fin d)] (hn : 2 ≤ n)
    {B : Mat d} {X : Fin n → Mat d} {δ z : ℝ} (hb : 0 ≤ B) (hb1 : B ≤ 1)
    (hX : ∀ i, IsSelfAdjoint (X i)) (hδ : 0 ≤ δ) (hnorm : ∀ i, ‖X i‖ ≤ δ)
    (hcent : ∑ i, X i = 0) (hz : 0 ≤ z) (hz1 : z < 1) (hnz : n * δ ^ 2 ≤ z)
    (hbudget : 2 * δ + 3*z - z^2 ≤ (1-z)^2) :
    ‖shuffled n (fun i ↦ B + X i)‖ ≤ 1 := by
  let J := energy n B X
  let K := quadratic n B X
  let R := shuffled n (fun i ↦ B + X i) - B ^ n + K
  have hnr : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨hJK, _, hJ, _⟩ := quadratic_energy_bounds hn le_rfl hb hb1 hX hnorm
  change 0 ≤ J - K at hJK
  change 0 ≤ J at hJ
  have hJs := IsSelfAdjoint.of_nonneg hJ
  have hKs : IsSelfAdjoint K := by simpa only [sub_sub_cancel] using hJs.sub (.of_nonneg hJK)
  have hRs : IsSelfAdjoint R := ((shuffled_selfAdjoint _ (fun i ↦
    (IsSelfAdjoint.of_nonneg hb).add (hX i))).sub ((IsSelfAdjoint.of_nonneg hb).pow n)).add hKs
  have hray (v : Vec d) : |(rayleigh v R).re| ≤ (rayleigh v J).re := by
    apply (Complex.abs_re_le_norm _).trans
    have h0 : 0 ≤ realRay v J := ray_nonneg hJ v
    have hd := decomposition hn le_rfl B X hcent
    change R = _ at hd
    let D (k : ℕ) := ∑ s ∈ ofDegree n k, maskMean B X s
    rw [hd, map_sum]
    calc
      _ ≤ ∑ r ∈ Finset.range (n-2), ‖rayleigh v (D (r+3))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range (n-2),
          ((r+2 : ℝ) * (n ^ ((r+1)/2) * δ^(r+1))) * realRay v J := by
        apply Finset.sum_le_sum
        intro r hr
        have hrn := Finset.mem_range.mp hr
        have h := single_degree (r := r+1) (by omega : r+1+2 ≤ n) le_rfl
          (by omega : 1 ≤ r+1) hb hb1 hδ hX hnorm hcent v
        simpa only [D, J, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
          div_self hnr, one_mul] using h
      _ ≤ realRay v J := by
        rw [← Finset.sum_mul]
        apply mul_le_of_le_one_left h0
        exact (parity_sum hδ hz hz1 hnz _).trans ((div_le_one (sq_pos_of_pos (sub_pos.mpr hz1))).mpr hbudget)
  have hΘ : (n : ℝ)^2 * δ^2 / n ≤ 1 := by
    rw [show (n : ℝ)^2 * δ^2 / n = n * δ^2 by field_simp]
    exact hnz.trans hz1.le
  apply (comparison_of_remainder_at_budget hn le_rfl hb hb1 hX hnorm (le_refl 1) hΘ _).2.2
  change -J ≤ R ∧ R ≤ J
  constructor
  · apply sub_nonneg.mp (nonneg_of_ray (hRs.sub hJs.neg) _)
    intro v
    simp only [map_sub, map_neg, Complex.sub_re, Complex.neg_re]
    linarith [(abs_le.mp (hray v)).1]
  · apply sub_nonneg.mp (nonneg_of_ray (hJs.sub hRs) _)
    intro v
    simp only [map_sub, Complex.sub_re]
    linarith [(abs_le.mp (hray v)).2]

/-- The critical coefficient of the even-degree majorant. -/
def parityConstant : ℝ := Real.sqrt ((5 - Real.sqrt 17) / 4)

theorem parityConstant_gt : (1 : ℝ) / 3 < parityConstant := by
  have h : Real.sqrt 17 < 41 / 9 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)

/-- A closed-form full-pass interval valid at every population size n ≥ 2. -/
theorem comparison_finite_parity {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (hstep : η ≤ parityConstant / (Real.sqrt n + 2 + parityConstant)) : Comparison n n η := by
  let a := parityConstant
  let x := Real.sqrt (n : ℝ)
  have ha : 0 < a := lt_trans (by norm_num) parityConstant_gt
  have hx : 0 < x := by dsimp [x]; positivity
  have hx2 : x^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hη1 : η < 1 := hstep.trans_lt ((div_lt_one (by positivity : 0 < x+2+a)).mpr (by linarith))
  let δ := η / (1-η)
  have hδ : 0 ≤ δ := div_nonneg hη (sub_pos.mpr hη1).le
  have hδa : (x+2)*δ ≤ a := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hη1)]
    linarith only [(le_div_iff₀ (by positivity : 0 < x + 2 + a)).mp hstep]
  let v := x*δ
  let z := (n : ℝ)*δ^2
  have hv0 : 0 ≤ v := mul_nonneg hx.le hδ
  have hv : v + 2*δ ≤ a := by dsimp [v]; linarith only [hδa]
  have hz : z = v^2 := by dsimp [z, v]; rw [mul_pow, hx2]
  have hz0 : 0 ≤ z := hz ▸ sq_nonneg _
  have hzle : z ≤ a^2 := hz ▸ pow_le_pow_left₀ hv0 (by linarith) 2
  have h17 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  have hr : 4 < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr' : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ha2 : a^2 = (5-Real.sqrt 17)/4 :=
    Real.sq_sqrt (by linarith : 0 ≤ (5-Real.sqrt 17)/4)
  have hz1 : z < 1 := by linarith [hzle, ha2]
  have hpoly : 1 - 5*z + 2*z^2 = (a^2-z)*(5-2*a^2-2*z) := by rw [ha2]; nlinarith
  have har : 1 ≤ a*Real.sqrt 17 := by
    have h13 : (1 : ℝ)/3 ≤ a := parityConstant_gt.le
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hr.le)]
  have hbudget : 2*δ ≤ 1-5*z+2*z^2 := calc
    _ ≤ (2*δ)*(a*Real.sqrt 17) := le_mul_of_one_le_right (by positivity) har
    _ = ((2*δ)*a)*Real.sqrt 17 := by ring
    _ ≤ ((a-v)*(a+v))*Real.sqrt 17 := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul (by linarith) (by linarith) ha.le (by linarith)
    _ = (a^2-z)*Real.sqrt 17 := by rw [hz]; ring
    _ ≤ (a^2-z)*(5-2*a^2-2*z) := mul_le_mul_of_nonneg_left (by linarith [ha2]) (sub_nonneg.mpr hzle)
    _ = _ := hpoly.symm
  intro d M h0 h1
  cases isEmpty_or_nonempty (Fin d) with
  | inl _ =>
    rw [Subsingleton.elim (shuffled n (step η M)) 0, norm_zero]
    positivity
  | inr _ =>
    obtain ⟨hB, hB1, hX, hnX⟩ := normalization_bounds (by omega : 0 < n) hη hη1 h0 h1
    have hnorm := norm_full_of_parity hn hB hB1 hX hδ hnX (centered_sum (by omega) η M) hz0 hz1
      le_rfl (by linarith only [hbudget])
    let ρ := scale η M
    have hρ : 0 < ρ := (sub_pos.mpr hη1).trans_le (scale_lower (by omega) hη hη1 h1)
    have heq : ρ ^ n • shuffled n (fun i ↦ normalizedMean η M + centered η M i) =
        shuffled n (step η M) := by
      simp_rw [normalized_step]
      rw [shuffled_smul, smul_smul]
      change (ρ ^ n * (ρ⁻¹) ^ n) • _ = _
      rw [← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_smul]
    rw [← heq, norm_smul, Real.norm_of_nonneg (pow_nonneg hρ.le n)]
    exact mul_le_of_le_one_right (pow_nonneg hρ.le n) hnorm

/-- A uniform comparison for all dimensions and every subcritical step up to the
coefficient obtained from the centered even-degree series. -/
theorem comparison_below_parity_constant {c : ℝ} (hc : 0 < c) (hct : c < parityConstant) :
    ∀ᶠ n : ℕ in atTop, ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), Comparison n n η := by
  let a := parityConstant
  have ha : 0 < a := hc.trans hct
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hs.eventually_ge_atTop (c*(2+a)/(a-c))]
    with n hn hN
  intro η hη
  apply comparison_finite_parity hn hη.1 (hη.2.trans _)
  have hx : 0 < Real.sqrt (n : ℝ) := by positivity
  apply (div_le_div_iff₀ hx (by positivity : 0 < Real.sqrt n + 2 + a)).mpr
  linarith only [(div_le_iff₀ (sub_pos.mpr hct)).mp hN]

/-- The universal asymptotic lower bound resulting from the two parity sums. -/
theorem scaled_radius_lower {c : ℝ} (hc : c < parityConstant) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * radius n n :=
  scaled_radius_lower_of_comparison (lt_trans (by norm_num) parityConstant_gt)
    (fun _ h ↦ comparison_below_parity_constant h.1 h.2) hc

end
end SquareRootBoundary.FullPass
