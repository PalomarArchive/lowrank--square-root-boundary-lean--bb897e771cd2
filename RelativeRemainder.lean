module

public import EndpointEstimate
public import QuadraticTerm
public import DegreeBounds

/-! # Summing the higher terms relative to the quadratic energy -/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open SquareRootBoundary.Energy
noncomputable section

def realRay {d : ℕ} (v : Vec d) : Mat d →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (rayleigh v)

/-- Each left endpoint contributes to equation (25). After the two positions have
been fixed there are at most `(m-2).choose r` choices of the remaining marks. -/
theorem sum_endpoint_energy {m n d r : ℕ} (hn : 2 ≤ n) {B : Mat d} {X : Fin n → Mat d}
    (hb : 0 ≤ B) (hx : ∀ i, IsSelfAdjoint (X i)) (v : Vec d) :
    (∑ s ∈ ofDegree m (r+2), ∑ i, localEnergy B (X i) s v) ≤
      ((m-2).choose r : ℝ) * ((n : ℝ)*(n-1)) * realRay v (energy m B X) := by
  let A := fun a b ↦ ∑ i, realRay v (B^a * middle B (X i) b * B^a)
  have hA (a b : ℕ) : 0 ≤ A a b := Finset.sum_nonneg (fun i _ ↦
    ray_nonneg (IsSelfAdjoint.conjugate_nonneg
      (IsSelfAdjoint.conjugate_nonneg (CStarAlgebra.pow_nonneg B b hb) (hx i))
      ((IsSelfAdjoint.of_nonneg hb).pow a)) v)
  have hs (a b : ℕ) (t : List Bool) : (∑ i, localEnergy B (X i)
      (List.replicate a false ++ true :: (List.replicate b false ++ true :: t)) v) = A a b := by
    simp only [localEnergy, leading_prefix, afterFirst_prefix]; rfl
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (n : ℝ) * (n-1) ≠ 0 := (mul_pos (by positivity) (by linarith)).ne'
  have hJE : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range (m-1-a), A a b) =
      ((n : ℝ)*(n-1)) * realRay v (energy m B X) := by
    rw [sum_gap_pairs m (fun a b _ ↦ A a b)]
    simp only [energy, gapSum, map_smul, map_sum, smul_eq_mul, A,
      ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [sum_first_gap m (r+1)]
  simp_rw [sum_first_gap _ r, hs, Finset.sum_const, degree_card, nsmul_eq_mul]
  calc
    _ ≤ ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range (m-1-a), ((m-2).choose r : ℝ) * A a b :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose r (by omega : m-1-a-1-b ≤ m-2)) (hA a b)
    _ = _ := by simp_rw [← Finset.mul_sum]; rw [hJE]; ring

/-- Relative bound for a single degree (including its sampling denominator). -/
theorem single_degree {m n d r : ℕ} [Nonempty (Fin d)] (hr : r+2 ≤ m) (hmn : m ≤ n) (hr' : 1 ≤ r)
    {B : Mat d} {X : Fin n → Mat d} {δ : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hδ : 0 ≤ δ) (hx : ∀ i, IsSelfAdjoint (X i)) (hnorm : ∀ i, ‖X i‖ ≤ δ)
    (hcent : ∑ i, X i = 0) (v : Vec d) :
    ‖rayleigh v (∑ s ∈ ofDegree m (r+2), maskMean B X s)‖ ≤
      (r+1 : ℝ) * ((n : ℝ)^(r/2) * (((m : ℝ)/n)*δ)^r) * realRay v (energy m B X) := by
  let k := r+2
  let S := ofDegree m k
  let C := (n.descFactorial k : ℝ)⁻¹ * ((k-1).factorial : ℝ) * (n : ℝ)^(k/2-1) * δ^(k-2)
  let H := fun s ↦ ∑ i, localEnergy B (X i) s v
  let J := realRay v (energy m B X)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hJ : 0 ≤ J := ray_nonneg (quadratic_energy_bounds (by omega : 2 ≤ m) hmn hb hb' hx hnorm).2.2.1 v
  have hsum (s : List Bool) (hs : s ∈ S) :
      ‖rayleigh v (maskMean B X s)‖ ≤ C * (H s + H s.reverse) / 2 := by
    have hks := ((mem_ofDegree ..).mp hs).2
    have ht : 3 ≤ marks s := by dsimp [k] at hks; omega
    simpa only [hks] using mask_endpoint_bound (by omega : 0 < n) hb hb' hδ hx hnorm hcent s ht v
  have hcoeff := selection_weight hmn hr
  have hN : k / 2 - 1 = r / 2 := by dsimp [k]; omega
  have hc' : C * ((m-2).choose r : ℝ) * ((n : ℝ)*(n-1)) ≤
      (r+1 : ℝ) * ((n : ℝ)^(r/2) * (((m : ℝ)/n)*δ)^r) := by
    have hh := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (n : ℝ)^(r/2) * δ^r)
    dsimp only [C]; rw [hN, show k-1 = r+1 by simp [k], show k-2 = r by simp [k]]
    rw [mul_pow]; convert hh using 1 <;> ring
  rw [map_sum]
  calc
    _ ≤ ∑ s ∈ S, ‖rayleigh v (maskMean B X s)‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ S, C * (H s + H s.reverse) / 2 := Finset.sum_le_sum hsum
    _ = C * ∑ s ∈ S, H s := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, sum_reverse m k H]
      ring
    _ ≤ C * (((m-2).choose r : ℝ) * ((n : ℝ)*(n-1)) * J) :=
      mul_le_mul_of_nonneg_left (sum_endpoint_energy (by omega : 2 ≤ n) hb hx v) hC
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc' hJ

/-- At the stated budget all higher terms together cost at most the quadratic energy. -/
theorem relative_remainder {m n d : ℕ} [Nonempty (Fin d)] (hm : 2 ≤ m) (hmn : m ≤ n)
    {B : Mat d} {X : Fin n → Mat d} {δ : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hδ : 0 ≤ δ) (hx : ∀ i, IsSelfAdjoint (X i)) (hnorm : ∀ i, ‖X i‖ ≤ δ)
    (hcent : ∑ i, X i = 0) (hΘ : (m : ℝ)^2 * δ^2 / n ≤ 1/9) :
    let J := energy m B X
    let R := shuffled m (fun i ↦ B + X i) - B ^ m + quadratic m B X
    (-J ≤ R ∧ R ≤ J) := by
  let J := energy m B X
  let K := quadratic m B X
  let R := shuffled m (fun i ↦ B + X i) - B^m + K
  have hn : 0 < n := by omega
  obtain ⟨hJK, _, hJ, _⟩ := quadratic_energy_bounds hm hmn hb hb' hx hnorm
  change 0 ≤ J - K at hJK
  change 0 ≤ J at hJ
  have hJs := IsSelfAdjoint.of_nonneg hJ
  have hKs : IsSelfAdjoint K := by
    simpa only [sub_sub_cancel] using hJs.sub (IsSelfAdjoint.of_nonneg hJK)
  have hRs : IsSelfAdjoint R := ((shuffled_selfAdjoint (m := m) (fun i ↦ B + X i)
    (fun i ↦ (IsSelfAdjoint.of_nonneg hb).add (hx i))).sub ((IsSelfAdjoint.of_nonneg hb).pow m)).add hKs
  let x := ((m : ℝ) / n) * δ
  have hxp : 0 ≤ x := mul_nonneg (by positivity) hδ
  have hs : x * Real.sqrt n ≤ 1/3 := scaled_increment hn hΘ
  have hnormR (v : Vec d) : ‖rayleigh v R‖ ≤ realRay v J := by
    have hjv : 0 ≤ realRay v J := ray_nonneg hJ v
    have hdec := decomposition hm hmn B X hcent
    change R = _ at hdec
    by_cases hm2 : m = 2
    · have he : m - 2 = 0 := by omega
      simpa only [hdec, he, Finset.range_zero, Finset.sum_empty, map_zero, norm_zero] using hjv
    have hn3 : 3 ≤ n := by omega
    have hpos : 0 < Real.sqrt (n : ℝ) := by positivity
    let D := fun k ↦ ∑ s ∈ ofDegree m k, maskMean B X s
    have cubic : ‖rayleigh v (D 3)‖ ≤ (2 / (3 * Real.sqrt n)) * realRay v J := by
      have h := single_degree (r := 1) (by omega : 1+2 ≤ m) hmn le_rfl hb hb' hδ hx hnorm hcent v
      change ‖rayleigh v (D 3)‖ ≤ _ at h
      norm_num only [Nat.cast_one, Nat.reduceDiv, pow_zero, pow_one, one_mul, one_add_one_eq_two] at h
      apply h.trans (mul_le_mul_of_nonneg_right _ hjv)
      apply (le_div_iff₀ (by positivity)).mpr
      change 2 * x * (3 * Real.sqrt n) ≤ 2
      nlinarith [hs]
    have higher (r : ℕ) (hr : r ∈ Finset.range (m-3)) :
        ‖rayleigh v (D (r+4))‖ ≤ (((r : ℝ)+3)*(1/3 : ℝ)^(r+2)) * realRay v J := by
      have hr' := Finset.mem_range.mp hr
      have h := single_degree (r := r+2) (by omega : r+2+2 ≤ m) hmn (by omega)
        hb hb' hδ hx hnorm hcent v
      have he : (r+2+1 : ℝ) = r+3 := by ring
      push_cast at h
      rw [he] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exponent_bound hn hxp hs (r+2)) (by positivity)) hjv)
    rw [hdec, map_sum]
    calc
      _ ≤ ∑ r ∈ Finset.range (m-2), ‖rayleigh v (D (r+3))‖ := norm_sum_le _ _
      _ = (∑ r ∈ Finset.range (m-3), ‖rayleigh v (D (r+4))‖) + ‖rayleigh v (D 3)‖ := by
        rw [show m-2 = m-3+1 by omega, Finset.sum_range_succ']
      _ ≤ (∑ r ∈ Finset.range (m-3), (((r : ℝ)+3)*(1/3 : ℝ)^(r+2)) * realRay v J) +
            (2/(3*Real.sqrt n))*realRay v J := add_le_add (Finset.sum_le_sum higher) cubic
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← add_mul, add_comm]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((degree_budget hn3 (m-3)).trans (by norm_num : (59/60 : ℝ) ≤ 1)) hjv
  change -J ≤ R ∧ R ≤ J
  have ha (v : Vec d) : |(rayleigh v R).re| ≤ (rayleigh v J).re :=
    (Complex.abs_re_le_norm _).trans (hnormR v)
  constructor
  · apply sub_nonneg.mp (nonneg_of_ray (hRs.sub hJs.neg) _)
    intro v
    simp only [map_sub, map_neg, Complex.sub_re, Complex.neg_re]
    linarith [(abs_le.mp (ha v)).1]
  · apply sub_nonneg.mp (nonneg_of_ray (hJs.sub hRs) _)
    intro v
    simp only [map_sub, Complex.sub_re]
    linarith [(abs_le.mp (ha v)).2]

end
end SquareRootBoundary.Expansion
