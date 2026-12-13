module

public import SimplexObstruction
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Bounds for the universal radius and the first crossing of the simplex axis -/

@[expose] public section
namespace SquareRootBoundary
namespace Simplex

open Set Filter
open scoped Topology
noncomputable section

/-- The signed Rayleigh quotient in equation (52), as a function of the rotation angle. -/
def coefficient (m : ℕ) (θ : ℝ) := Real.cos ((m : ℝ) * θ) / Real.cos θ ^ m

private theorem angle_range {m : ℕ} (hm : 2 ≤ m) :
    0 < Real.pi / (2 * m) ∧ Real.pi / (2 * m) < Real.pi / (m + 1 : ℝ) ∧
      Real.pi / (m + 1 : ℝ) < Real.pi / 2 := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨by positivity, div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith),
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)⟩

private theorem phase_range {m : ℕ} (hm : 2 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Icc (Real.pi / (2 * m)) (Real.pi / (m + 1 : ℝ))) :
    Real.pi / 2 ≤ m * θ ∧ m * θ ≤ Real.pi := by
  have h : (0 : ℝ) < m := by positivity
  constructor
  · have := (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mp hθ.1
    linarith
  · have := (le_div_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mp hθ.2
    have hθ0 := (angle_range hm).1.le.trans hθ.1
    linarith

private theorem coefficient_strictAntiOn {m : ℕ} (hm : 2 ≤ m) :
    StrictAntiOn (coefficient m) (Icc (Real.pi / (2 * m)) (Real.pi / (m + 1 : ℝ))) := by
  intro x hx y hy hxy
  have ⟨hp, _, hu⟩ := angle_range hm
  have hpos : (0 : ℝ) < m := by positivity
  have hcx := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans_lt hu⟩
  have hcy := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2.trans_lt hu⟩
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (hp.le.trans hx.1)
    (hy.2.trans (hu.le.trans (by linarith [Real.pi_pos]))) hxy
  have hphx := phase_range hm hx
  have hphy := phase_range hm hy
  have htop := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ (m : ℝ) * x by linarith [Real.pi_pos]) hphy.2 (mul_lt_mul_of_pos_left hxy hpos)
  have hneg : Real.cos ((m : ℝ) * x) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hphx.1
    (by linarith [hphx.2, Real.pi_pos])
  calc
    coefficient m y < Real.cos ((m : ℝ) * x) / Real.cos y ^ m :=
      div_lt_div_of_pos_right htop (pow_pos hcy m)
    _ ≤ coefficient m x := by
      apply (div_le_div_iff₀ (pow_pos hcy m) (pow_pos hcx m)).mpr
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hcy.le hcos.le m) hneg

private theorem coefficient_left {m : ℕ} (hm : 2 ≤ m) :
    coefficient m (Real.pi / (2 * m)) = 0 := by
  have hh : (m : ℝ) ≠ 0 := by positivity
  have he : (m : ℝ) * (Real.pi / (2 * m)) = Real.pi / 2 := by field_simp
  simp [coefficient, he]

private theorem coefficient_right {m : ℕ} (hm : 2 ≤ m) :
    coefficient m (Real.pi / (m + 1 : ℝ)) < -1 := by
  let θ := Real.pi / (m + 1 : ℝ)
  obtain ⟨hp, hl, hu⟩ := angle_range hm
  have hθ : 0 < θ := hp.trans hl
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu⟩
  have hc1 : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
      (show θ ≤ Real.pi by linarith [Real.pi_pos]) hθ
  have he : (m : ℝ) * θ = Real.pi - θ := by dsimp [θ]; field_simp; ring
  change Real.cos ((m : ℝ) * θ) / Real.cos θ ^ m < -1
  rw [he, Real.cos_pi_sub, div_lt_iff₀ (pow_pos hc m)]
  have hpow := pow_lt_pow_right_of_lt_one₀ hc hc1 (show 1 < m by omega)
  simpa using hpow

/-- The first negative-axis crossing lies strictly before the explicit bad angle `π/(m+1)`.
Every angle immediately to its right gives a genuine matrix counterexample. -/
theorem first_crossing {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∃! θ, θ ∈ Ioo (Real.pi / (2 * m)) (Real.pi / (m + 1 : ℝ)) ∧
      coefficient m θ = -1 ∧ radius m n ≤ angleRate n θ := by
  let a := Real.pi / (2 * (m : ℝ))
  let b := Real.pi / ((m : ℝ) + 1)
  obtain ⟨ha, hab, hb⟩ := angle_range hm
  have hcont : ContinuousOn (coefficient m) (Icc a b) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact pow_ne_zero _ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos],
      hx.2.trans_lt hb⟩).ne'
  obtain ⟨x, hx, hval⟩ := intermediate_value_Ioo' hab.le hcont
    (show (-1 : ℝ) ∈ Ioo (coefficient m b) (coefficient m a) from
      ⟨coefficient_right hm, by rw [show coefficient m a = 0 from coefficient_left hm]; norm_num⟩)
  have hanti := coefficient_strictAntiOn hm
  refine ⟨x, ⟨hx, hval, ?_⟩, ?_⟩
  · have hbad (y : ℝ) (hy : y ∈ Ioo x b) : radius m n ≤ angleRate n y := by
      have hy' := hanti (Ioo_subset_Icc_self hx) ⟨(hx.1.trans hy.1).le, hy.2.le⟩ hy.1
      rw [hval] at hy'
      have hpos := (ha.trans hx.1).trans hy.1
      have hhigh := hy.2.trans hb
      have hcy := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhigh⟩
      apply radius_le_of_angle (by omega) hmn hpos hhigh
      exact (div_lt_iff₀ (pow_pos hcy m)).mp hy' |>.trans_eq (neg_one_mul _)
    have hcx := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans hb⟩
    have ht := Real.tan_pos_of_pos_of_lt_pi_div_two (ha.trans hx.1) (hx.2.trans hb)
    have hRate : ContinuousAt (angleRate n) x := by
      unfold angleRate rate
      have htan : ContinuousAt Real.tan x := Real.continuousAt_tan.mpr hcx.ne'
      fun_prop (disch := positivity)
    apply ge_of_tendsto (hRate.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y hy hyb
    exact hbad y ⟨hy, hyb⟩
  · intro y hy
    exact hanti.injOn (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hx) (hy.2.1.trans hval.symm)

private theorem tan_pi_div_bounds {m : ℕ} (hm8 : 8 ≤ m) :
    0 ≤ Real.tan (Real.pi / m) ∧ Real.tan (Real.pi / m) ≤ 4 / m := by
  have hm0 : (0 : ℝ) < m := by positivity
  let θ := Real.pi / (m : ℝ)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθh : θ ≤ 1 / 2 := by
    apply (div_le_iff₀ hm0).mpr
    have : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    linarith [Real.pi_lt_four]
  have hc : 7 / 8 ≤ Real.cos θ := by
    have bound := Real.one_sub_sq_div_two_le_cos (x := θ)
    nlinarith [mul_nonneg (sub_nonneg.mpr hθh) (show 0 ≤ 1 / 2 + θ by linarith)]
  have htv : Real.tan θ ≤ 4 / (m : ℝ) := by
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ (by linarith) hm0]
    have hh := mul_le_mul_of_nonneg_right (Real.sin_le hθ.le) hm0.le
    have he : θ * m = Real.pi := by dsimp [θ]; field_simp
    rw [he] at hh
    linarith [Real.pi_lt_d2]
  exact ⟨(Real.tan_pos_of_pos_of_lt_pi_div_two hθ (by linarith [Real.pi_gt_three])).le, htv⟩

/-- For a complete pass of at least sixteen updates, the half-turn parameter is admissible. -/
theorem full_half_turn_feasible {n : ℕ} (hn : 16 ≤ n) :
    Real.sqrt ((n : ℝ) - 1) * Real.tan (Real.pi / n) ≤ 1 := by
  obtain ⟨_, htan⟩ := tan_pi_div_bounds (by omega : 8 ≤ n)
  have hn0 : 0 < (n : ℝ) := by positivity
  have hs : 4 ≤ Real.sqrt (n : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast (show 4 ^ 2 ≤ n by omega))
  have hs' : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  calc Real.sqrt ((n : ℝ) - 1) * Real.tan (Real.pi / n)
        ≤ Real.sqrt ((n : ℝ) - 1) * (4 / n) := mul_le_mul_of_nonneg_left htan (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt n * (4 / n) := mul_le_mul_of_nonneg_right hs' (by positivity)
      _ ≤ 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hn0, one_mul]
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),
          mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg (n : ℝ))]

/-- The half-turn witness lies strictly inside the critical interval, already for n ≥ 16. -/
theorem full_pass_witness_below_endpoint {n : ℕ} (hn : 16 ≤ n) :
    Real.sqrt n * angleRate n (Real.pi / n) < 2 * Real.pi := by
  let θ := Real.pi / n
  let β := Real.sqrt ((n : ℝ)-1) * Real.tan θ
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < Real.pi/2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hcos := Real.cos_pos_of_mem_Ioo ⟨(by linarith [Real.pi_pos]), hθ'⟩
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ'
  have hβ : 0 < β := mul_pos (Real.sqrt_pos.mpr (by linarith)) ht
  have hs₀ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith [Real.pi_pos] : θ ≤ Real.pi)
  have hsin := pow_le_pow_left₀ hs₀ (Real.sin_le hθ.le) 2
  have hpi : Real.pi^2 ≤ n := (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2).trans (by simpa only [show (4 : ℝ)^2 = 16 by norm_num] using hn')
  have hθsq : θ^2 ≤ 1 / (n : ℝ) := by
    dsimp only [θ]
    rw [div_pow, div_le_div_iff₀ (by positivity) hn₀]
    nlinarith [mul_le_mul_of_nonneg_right hpi hn₀.le]
  have hsqrt : Real.sqrt ((n : ℝ)-1) ≤ Real.sqrt n * Real.cos θ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hcos.le)).mp
    rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt hn₀.le]
    have h := mul_le_mul_of_nonneg_left (hsin.trans hθsq) hn₀.le
    rw [mul_one_div_cancel hn₀.ne'] at h
    nlinarith [congrArg ((n : ℝ) * ·) (Real.sin_sq_add_cos_sq θ)]
  have hbnd : Real.sqrt n * β ≤ Real.pi := by
    have hθn : (n : ℝ) * θ = Real.pi := by dsimp [θ]; field_simp
    calc
      _ ≤ Real.sqrt n * ((Real.sqrt n * Real.cos θ) * Real.tan θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt ht.le) (Real.sqrt_nonneg _)
      _ = (Real.sqrt n)^2 * Real.sin θ := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp
      _ = (n : ℝ) * Real.sin θ := by rw [Real.sq_sqrt hn₀.le]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.sin_le hθ.le) hn₀.le).trans_eq hθn
  change Real.sqrt n * (2*β / (1+β)) < _
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos Real.pi_pos hβ]

/-- The uniform numerical upper bound in (12). -/
theorem radius_upper {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    radius m n ≤ min 1 (8 * Real.sqrt n / ((m : ℝ) + Real.sqrt n)) := by
  apply le_min (radius_le_one m n)
  let s := Real.sqrt (n : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hden : 0 < (m : ℝ) + s := by positivity
  by_cases hsmall : (m : ℝ) ≤ 7 * s
  · exact (radius_le_one m n).trans ((le_div_iff₀ hden).mpr (by linarith))
  · push Not at hsmall
    have h1 : 1 < s := by nlinarith
    have hm8 : 8 ≤ m := by exact_mod_cast (show 7 < (m : ℝ) by linarith)
    have hm0 : (0 : ℝ) < m := by positivity
    let θ := Real.pi / (m : ℝ)
    obtain ⟨ht, htv⟩ := tan_pi_div_bounds hm8
    have hs' : Real.sqrt ((n : ℝ) - 1) ≤ s := Real.sqrt_le_sqrt (by linarith)
    let β := Real.sqrt ((n : ℝ) - 1) * Real.tan θ
    have hb : 0 ≤ β := mul_nonneg (Real.sqrt_nonneg _) ht
    have hbound : β ≤ 4 * s / m := by
      calc β ≤ Real.sqrt ((n : ℝ) - 1) * (4 / m) := mul_le_mul_of_nonneg_left htv (Real.sqrt_nonneg _)
           _ ≤ s * (4 / m) := mul_le_mul_of_nonneg_right hs' (by positivity)
           _ = _ := by ring
    have hprod := (le_div_iff₀ hm0).mp hbound
    apply ((half_turn (by omega : 3 ≤ m) hmn).2.2).trans
    change 2 * β / (1 + β) ≤ 8 * s / (m + s)
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    nlinarith [mul_nonneg hb hs.le]

/-- The explicit full-pass counterexample steps have leading constant `2π`, as in (13). -/
theorem full_pass_witness_limit :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * angleRate n (Real.pi / n)) atTop (𝓝 (2 * Real.pi)) := by
  let θ (n : ℕ) := Real.pi / n
  let β (n : ℕ) := Real.sqrt ((n : ℝ) - 1) * Real.tan (θ n)
  have hθ : Tendsto θ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat Real.pi, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (show 0 < θ n by dsimp [θ]; positivity).ne'
  have htan := Real.tendsto_tan_div_nhdsNE_zero.comp hθ
  have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (1 - 1 / (n : ℝ))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    simpa only [sub_zero, Real.sqrt_one] using h.sqrt
  have hscaled : Tendsto (fun n : ℕ ↦ Real.sqrt n * β n) atTop (𝓝 Real.pi) := by
    have h := (hsq.mul htan).mul_const Real.pi
    rw [one_mul, one_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hs : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hdiv : (1 - 1 / (n : ℝ)) = (n - 1) / n := by field_simp
    simp only [Function.comp_apply, θ, β, hdiv, Real.sqrt_div' _ (Nat.cast_nonneg n)]
    field_simp [Real.pi_ne_zero]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hb : Tendsto β atTop (𝓝 0) := by
    apply (hscaled.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_div_cancel_left₀ _ (show Real.sqrt (n : ℝ) ≠ 0 by positivity)
  have hd : Tendsto (fun n ↦ 1 + β n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hb
  have hr := (hscaled.const_mul 2).div hd (by norm_num)
  rw [div_one] at hr
  apply hr.congr
  intro n
  dsimp [angleRate, rate, θ, β]
  ring

/-- Asymptotic upper half of (59), expressed without assuming convergence of the radius. -/
theorem full_pass_eventual_upper {c : ℝ} (hc : 2 * Real.pi < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n * radius n n < c := by
  filter_upwards [eventually_ge_atTop 3, full_pass_witness_limit.eventually_lt_const hc]
    with n hn hlim
  exact (mul_le_mul_of_nonneg_left (half_turn hn le_rfl).2.2 (Real.sqrt_nonneg _)).trans_lt hlim

end
end Simplex
end SquareRootBoundary
