module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-! # Uniform constants from the scalar energy and damping inequalities -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Real
noncomputable section

/-- A short, fixed time absorbs an arbitrarily small multiple of the displacement.
The choice of time is independent of the matrix dimension and the drift. -/
theorem absorb_damping {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ) :
    ∃ K ≥ (0 : ℝ), ∀ {H B D : ℝ}, 0 ≤ B →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        sqrt (1 - exp (-2 * t)) * H ≤ sqrt 2 * D + t * sqrt C * B) →
      H ≤ K * D + θ * B := by
  let t := min 1 (θ ^ 2 / (2 * (1 + C)))
  have hd : 0 < 2 * (1 + C) := by linarith
  have ht : 0 < t := lt_min zero_lt_one (div_pos (sq_pos_of_pos hθ) hd)
  have ht₁ : t ≤ 1 := min_le_left ..
  have htθ : t * (2 * (1 + C)) ≤ θ ^ 2 := (le_div_iff₀ hd).mp (min_le_right ..)
  have hex : Real.exp (-2 * t) ≤ (1 + 2 * t)⁻¹ := by
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * t)])
  have hfrac : t / 2 ≤ 1 - (1 + 2 * t)⁻¹ := by
    have hid : 1 - (1 + 2 * t)⁻¹ = (2 * t) / (1 + 2 * t) := by
      field_simp [show 1 + 2 * t ≠ 0 by linarith]
      ring
    rw [hid, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  let s := sqrt (1 - exp (-2 * t))
  have hw : t / 2 ≤ 1 - exp (-2 * t) := hfrac.trans (sub_le_sub_left hex _)
  have hs : 0 < s := Real.sqrt_pos.mpr ((half_pos ht).trans_le hw)
  have hs2 : s ^ 2 = 1 - exp (-2 * t) := Real.sq_sqrt ((half_pos ht).le.trans hw)
  have hcoef : t * sqrt C ≤ θ * s := by
    apply (sq_le_sq₀ (mul_nonneg ht.le (sqrt_nonneg _)) (mul_nonneg hθ.le hs.le)).mp
    rw [mul_pow, Real.sq_sqrt hC, mul_pow, hs2]
    nlinarith [mul_le_mul_of_nonneg_left htθ ht.le,
      mul_le_mul_of_nonneg_left hw (sq_nonneg θ), sq_nonneg t]
  refine ⟨sqrt 2 / s, div_nonneg (sqrt_nonneg _) hs.le, ?_⟩
  intro H B D hB h
  have h' := (h t ⟨ht, ht₁⟩).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hB))
  change s * H ≤ sqrt 2 * D + θ * s * B at h'
  have heq : s * (sqrt 2 / s * D + θ * B) = sqrt 2 * D + θ * s * B := by field_simp
  rw [← heq] at h'
  exact (mul_le_mul_iff_right₀ hs).mp h'

private theorem speed_bound {H A E D B : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (h : B ^ 2 ≤ H ^ 2 + 4 * E * D + 2 * A * B) :
    B ≤ H + 2 * A + 2 * sqrt (E * D) := by
  let S := sqrt (E * D)
  have hs : 0 ≤ S := sqrt_nonneg _
  have hs2 : S ^ 2 = E * D := sq_sqrt (mul_nonneg hE hD)
  by_cases hb : B ≤ 2 * A
  · linarith
  have h' : (B - 2 * A) ^ 2 ≤ (H + 2 * S) ^ 2 := by
    nlinarith [mul_nonneg hA (sub_nonneg.mpr (le_of_not_ge hb)), mul_nonneg hH hs]
  have hle := (sq_le_sq₀ (by linarith : 0 ≤ B - 2 * A) (by positivity : 0 ≤ H + 2 * S)).mp h'
  linarith

/-- Coercivity at the positive endpoint. E and D are the square roots of energy and
deficit, A and J are the low and high covariance amplitudes, and H is the drift amplitude. -/
theorem positive_endpoint_coercivity {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ κ > (0 : ℝ), ∀ {E D A H J B : ℝ}, 0 ≤ E → 0 ≤ D → 0 ≤ A → 0 ≤ H → 0 ≤ B →
      E ≤ H + A + J → A ^ 2 ≤ K * (D ^ 2 + E * D) →
      B ^ 2 ≤ H ^ 2 + 4 * E * D + 2 * A * B →
      H ≤ M * D + B / 2 → J ≤ K * (D + B) → κ * E ^ 2 ≤ D ^ 2 := by
  let r := sqrt K
  let b := 2 * M + 4 * r + 4
  let c := M + b / 2 + r + K * (1 + b) + 1
  have hr : 0 ≤ r := sqrt_nonneg _
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let u := 2 * c + c ^ 2
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨(u ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hu), ?_⟩
  intro E D A H J B hE hD hA hH hB hsum hlo hspeed hdam hchaos
  let S := sqrt (E * D)
  have hs : 0 ≤ S := sqrt_nonneg _
  have hs2 : S ^ 2 = E * D := sq_sqrt (mul_nonneg hE hD)
  have hr2 : r ^ 2 = K := sq_sqrt hK
  have hA' : A ≤ r * (D + S) := by
    apply (sq_le_sq₀ hA (mul_nonneg hr (add_nonneg hD hs))).mp
    rw [mul_pow, hr2]
    exact hlo.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hD hs]) hK)
  have hB' : B ≤ b * (D + S) := by
    have hv := speed_bound hH hA hE hD hspeed
    change B ≤ H + 2 * A + 2 * S at hv
    dsimp only [b]
    nlinarith [mul_nonneg hM hs]
  have hJ' : J ≤ K * ((1 + b) * (D + S)) :=
    hchaos.trans (mul_le_mul_of_nonneg_left (by nlinarith) hK)
  have hE' : E ≤ c * (D + S) := by
    dsimp only [c]
    nlinarith [mul_nonneg hM hs]
  have hED : E ≤ u * D := by
    have hY := sq_nonneg (sqrt E - c * sqrt D)
    have hsd : S = sqrt E * sqrt D := Real.sqrt_mul hE _
    rw [sub_sq, mul_pow, sq_sqrt hE, sq_sqrt hD] at hY
    dsimp only [u]
    rw [hsd] at hE'
    nlinarith
  have hsq := pow_le_pow_left₀ hE hED 2
  rw [mul_pow] at hsq
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hu)).mpr hsq

/-- Coercivity at the negative endpoint, using the norm bound on the full displacement. -/
theorem negative_endpoint_coercivity {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ κ > (0 : ℝ), ∀ {V D P H B : ℝ}, 0 ≤ V → 0 ≤ D → 0 ≤ P → 0 ≤ H →
      V ≤ H + P → P ^ 2 ≤ K * (D ^ 2 + V * D) →
      H ≤ M * D + B / 4 → B ≤ 2 * V → κ * V ^ 2 ≤ D ^ 2 := by
  let r := sqrt K
  let c := 2 * (M + r) + 1
  have hr : 0 ≤ r := sqrt_nonneg _
  have hc : 0 < c := by dsimp [c]; positivity
  let u := 2 * c + c ^ 2
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨(u ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hu), ?_⟩
  intro V D P H B hV hD hP hH hsum hlo hdam hB
  let S := sqrt (V * D)
  have hs : 0 ≤ S := sqrt_nonneg _
  have hs2 : S ^ 2 = V * D := sq_sqrt (mul_nonneg hV hD)
  have hr2 : r ^ 2 = K := sq_sqrt hK
  have hP' : P ≤ r * (D + S) := by
    apply (sq_le_sq₀ hP (mul_nonneg hr (add_nonneg hD hs))).mp
    rw [mul_pow, hr2]
    exact hlo.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hD hs]) hK)
  have hV' : V ≤ c * (D + S) := by dsimp only [c]; nlinarith [mul_nonneg hM hs]
  have hVD : V ≤ u * D := by
    have hY := sq_nonneg (sqrt V - c * sqrt D)
    rw [sub_sq, mul_pow, sq_sqrt hV, sq_sqrt hD] at hY
    change V ≤ c * (D + sqrt (V * D)) at hV'
    rw [Real.sqrt_mul hV] at hV'
    dsimp only [u]
    nlinarith
  have hsq := pow_le_pow_left₀ hV hVD 2
  rw [mul_pow] at hsq
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hu)).mpr hsq

end
end SquareRootBoundary.FullPass
