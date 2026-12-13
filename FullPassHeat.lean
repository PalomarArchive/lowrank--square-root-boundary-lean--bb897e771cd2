module

public import FullPassDrift
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # The heat semigroup and the two endpoint factors in the finite-shuffle remainder -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Energy MeasureTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def heat {d : ℕ} (L : Mat d) (t : ℝ) : Mat d := cfc (fun x : ℝ ↦ Real.exp (-t * x)) L

theorem heat_eq_exp {d : ℕ} {L : Mat d} (hL : IsSelfAdjoint L) (t : ℝ) :
    heat L t = NormedSpace.exp ((-t) • L) := by
  rw [← CFC.real_exp_eq_normedSpace_exp (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hL)]
  exact cfc_comp_smul (-t) Real.exp L

theorem heat_contraction {d : ℕ} {L : Mat d} (hL : 0 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ heat L t ∧ heat L t ≤ 1 ∧ ‖heat L t‖ ≤ 1 := by
  have h (x) (hx : x ∈ spectrum ℝ L) : Real.exp (-t * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (spectrum_nonneg_of_nonneg hL hx))
  exact ⟨cfc_nonneg (fun x _ ↦ (Real.exp_pos _).le), cfc_le_one _ _ h,
    norm_cfc_le zero_le_one fun x hx ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (h x hx)⟩

private theorem cfc_spectral_sum {d : ℕ} (L : Mat d) (f : ℝ → ℝ) :
    cfc f L = ∑ a ∈ L.finite_real_spectrum.toFinset,
      f a • cfc (fun x : ℝ ↦ if x = a then (1 : ℝ) else 0) L := by
  classical
  let S := L.finite_real_spectrum.toFinset
  let e (a x : ℝ) : ℝ := if x = a then 1 else 0
  have cont (g : ℝ → ℝ) := L.finite_real_spectrum.continuousOn g
  have h (a) := cfc_const_mul (f a) (e a) L (cont _)
  change cfc f L = ∑ a ∈ S, f a • cfc (e a) L
  simp_rw [← h]
  rw [← cfc_sum (fun a x ↦ f a * e a x) L S (fun _ _ ↦ cont _)]
  apply cfc_congr
  intro x hx
  have hmem : x ∈ S := L.finite_real_spectrum.mem_toFinset.mpr hx
  simp [e, hmem, eq_comm]

private theorem integral_heat_sq {d : ℕ} {L : Mat d} (hL : IsSelfAdjoint L) :
    (∫ s in (0 : ℝ)..1, heat L s ^ 2) =
      cfc (fun x : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.exp (-2 * s * x)) L := by
  let S := L.finite_real_spectrum.toFinset
  let P (a : ℝ) := cfc (fun x : ℝ ↦ if x = a then (1 : ℝ) else 0) L
  have h (s : ℝ) : heat L s ^ 2 = ∑ a ∈ S, Real.exp (-2 * s * a) • P a := by
    rw [heat, ← cfc_pow _ 2 L (ha := hL)]
    rw [← cfc_spectral_sum L (fun a ↦ Real.exp (-2 * s * a))]
    apply cfc_congr
    intro x _
    change Real.exp (-s * x) ^ 2 = Real.exp (-2 * s * x)
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [cfc_spectral_sum L (fun x ↦ ∫ s in (0 : ℝ)..1, Real.exp (-2 * s * x))]
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun a _ ↦ Continuous.intervalIntegrable
    (u := fun s : ℝ ↦ Real.exp (-2 * s * a) • P a) (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_smul_const, P, S]

theorem integrated_heat_le {d : ℕ} {L : Mat d} (hL : 0 ≤ L) :
    (∫ s in (0 : ℝ)..1, heat L s ^ 2) ≤ lowProjection L + highInverse L := by
  rw [integral_heat_sq (.of_nonneg hL), lowProjection, highInverse, ← cfc_add L _ _
    (L.finite_real_spectrum.continuousOn _) (L.finite_real_spectrum.continuousOn _)]
  apply cfc_mono _ (L.finite_real_spectrum.continuousOn _) (L.finite_real_spectrum.continuousOn _)
  intro x hx
  have hx0 := spectrum_nonneg_of_nonneg hL hx
  by_cases hx1 : x ≤ 1
  · have hm : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
    simp only [ite_eq_left hm, ite_eq_right (not_lt.mpr hx1), add_zero]
    calc ∫ s in (0 : ℝ)..1, Real.exp (-2 * s * x) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
           apply intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable
             (u := fun s : ℝ ↦ Real.exp (-2 * s * x)) (by fun_prop) _ _) (by simp)
           intro s hs
           apply Real.exp_le_one_iff.mpr
           exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs.1) hx0
         _ = _ := by simp
  · have hgt := lt_of_not_ge hx1
    have hxpos : 0 < x := zero_lt_one.trans hgt
    have hnm : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hx1 h.2
    simp only [ite_eq_right hnm, ite_eq_left hgt, zero_add]
    have hD (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s * x) / (-2 * x))
        (Real.exp (-2 * t * x)) t := by
      have hd := ((((hasDerivAt_id t).const_mul (-2 : ℝ)).mul_const x).exp).div_const (-2 * x)
      have hne : -2 * x ≠ 0 := mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hxpos.ne'
      simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hne] using hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t)
      ((show Continuous (fun s : ℝ ↦ Real.exp (-2 * s * x)) by fun_prop).intervalIntegrable _ _)]
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    field_simp [hxpos.ne']
    linarith [Real.exp_pos (-(2 * x))]

theorem heat_minus_low_sq {d : ℕ} {L : Mat d} (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let P := lowProjection L
    (heat L t - P) ^ 2 ≤ 1 - P + P * L * P := by
  intro P
  let χ (x : ℝ) : ℝ := if x ∈ Set.Icc (0 : ℝ) 1 then 1 else 0
  let f (x : ℝ) := Real.exp (-t * x)
  have hc (g : ℝ → ℝ) := L.finite_real_spectrum.continuousOn g
  have hl : IsSelfAdjoint L := .of_nonneg hL
  have hpt (x : ℝ) (hx : x ∈ spectrum ℝ L) :
      (f x - χ x) ^ 2 ≤ 1 - χ x + χ x * x * χ x := by
    have hx0 := spectrum_nonneg_of_nonneg hL hx
    have htx : 0 ≤ t * x := mul_nonneg ht.1 hx0
    have hf0 : 0 ≤ f x := (Real.exp_pos _).le
    have hf1 : f x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    by_cases hx1 : x ≤ 1
    · have hm : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
      simp only [χ, ite_eq_left hm, sub_self, zero_add, one_mul, mul_one]
      have hlin : 1 - t * x ≤ f x := by dsimp [f]; linarith [Real.add_one_le_exp (-t * x)]
      have hmul := mul_le_mul_of_nonneg_right ht.2 hx0
      nlinarith [mul_nonneg hf0 (sub_nonneg.mpr hf1)]
    · have hm : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hx1 h.2
      simpa only [χ, ite_eq_right hm, sub_zero, zero_mul, add_zero] using pow_le_one₀ hf0 hf1 (n := 2)
  have h := cfc_mono (a := L) hpt (hc _) (hc _)
  rw [cfc_pow _ 2 L (hc _) hl, cfc_sub f χ L (hc _) (hc _), cfc_add L _ _ (hc _) (hc _),
    cfc_sub (fun _ : ℝ ↦ 1) χ L (hc _) (hc _), cfc_const (1 : ℝ) L hl, map_one,
    cfc_mul (fun x ↦ χ x * x) χ L (hc _) (hc _),
    cfc_mul χ (fun x : ℝ ↦ x) L (hc _) (hc _), cfc_id' ℝ L hl] at h
  exact h

private def sandwich {d : ℕ} (A : Mat d) : Mat d →L[ℝ] Mat d :=
  ((ContinuousLinearMap.mul ℝ (Mat d)).flip A).comp (ContinuousLinearMap.mul ℝ (Mat d) A)

private theorem sandwich_apply {d : ℕ} (A B : Mat d) : sandwich A B = A * B * A := rfl

/-- After integrating the first heat gap, the two endpoint factors cost only the energy
of the initial vector, even when the drift norm is arbitrarily large. -/
theorem integrated_endpoint {n d : ℕ} {L : Mat d} (hL : 0 ≤ L) {X : Fin n → Mat d}
    (hX : ∀ i, IsSelfAdjoint (X i)) {δ : ℝ} (hnorm : ∀ i, ‖X i‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (v : Vec d) :
    (∑ i, ∫ s in (0 : ℝ)..1, ‖op (heat L s * X i * heat L t) v‖ ^ 2) ≤
      (2 * (1 + (n : ℝ) * δ ^ 2)) * (rayleigh v (driftEnergy L X)).re := by
  let P := lowProjection L
  let W := P + highInverse L
  let B := heat L t
  let R := B - P
  let V := 1 - P + P * L * P
  let K := ∫ s in (0 : ℝ)..1, heat L s ^ 2
  let D := ∑ i, X i * K * X i
  let Q := ∑ i, X i * W * X i
  let C := (n : ℝ) * δ ^ 2
  let J := driftEnergy L X
  have hl : IsSelfAdjoint L := .of_nonneg hL
  have hp := (lowProjection_spec hl).1
  have hb : IsSelfAdjoint B := IsSelfAdjoint.cfc
  have hr : IsSelfAdjoint R := hb.sub hp.isSelfAdjoint
  have hK : 0 ≤ K := by
    dsimp only [K]
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg fun s ↦ (show IsSelfAdjoint (heat L s) from IsSelfAdjoint.cfc).sq_nonneg
  have hV : 0 ≤ V := add_nonneg (sub_nonneg.mpr hp.le_one)
    (IsSelfAdjoint.conjugate_nonneg hL hp.isSelfAdjoint)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ IsSelfAdjoint.conjugate_nonneg hK (hX i)
  have hDQ : D ≤ Q := Finset.sum_le_sum fun i _ ↦
    IsSelfAdjoint.conjugate_le_conjugate (integrated_heat_le hL) (hX i)
  have hQ := hD.trans hDQ
  have hJ : J = V + P * Q * P := by simp only [J, V, Q, P, W, driftEnergy, Finset.mul_sum, Finset.sum_mul]
  have hPJ : P * Q * P ≤ J := hJ ▸ le_add_of_nonneg_left hV
  have hVJ : V ≤ J := hJ ▸ le_add_of_nonneg_right (IsSelfAdjoint.conjugate_nonneg hQ hp.isSelfAdjoint)
  have hW1 : W ≤ 1 := (spectral_weights hL).2.1
  have hDC : D ≤ C • (1 : Mat d) := by
    apply hDQ.trans
    have hx2 (i) : X i * W * X i ≤ δ ^ 2 • (1 : Mat d) := calc
      _ ≤ X i * 1 * X i := IsSelfAdjoint.conjugate_le_conjugate hW1 (hX i)
      _ = X i ^ 2 := by rw [mul_one, pow_two]
      _ ≤ ‖X i ^ 2‖ • 1 := by
        simpa only [Algebra.algebraMap_eq_smul_one] using ((hX i).pow 2).le_algebraMap_norm_self
      _ ≤ _ := smul_le_smul_of_nonneg_right
        ((norm_pow_le' _ (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2)) zero_le_one
    simpa only [Q, C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hx2 i
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hR : R * D * R ≤ C • J := by
    have h := IsSelfAdjoint.conjugate_le_conjugate hDC hr
    rw [mul_smul_comm, mul_one, smul_mul_assoc, ← pow_two] at h
    exact h.trans (smul_le_smul_of_nonneg_left ((heat_minus_low_sq hL ht).trans hVJ) hC)
  have hP : P * D * P ≤ J := (IsSelfAdjoint.conjugate_le_conjugate hDQ hp.isSelfAdjoint).trans hPJ
  have hsplit : B * D * B ≤ (2 : ℝ) • (P * D * P + R * D * R) := by
    have hpp := IsSelfAdjoint.conjugate_nonneg hD (hp.isSelfAdjoint.sub hr)
    apply sub_nonneg.mp
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    convert hpp using 1
    dsimp only [R]
    noncomm_ring
  have hmat : B * D * B ≤ (2 * (1 + C)) • J := calc
    _ ≤ _ := hsplit
    _ ≤ (2 : ℝ) • (J + C • J) := smul_le_smul_of_nonneg_left (add_le_add hP hR) (by norm_num)
    _ = _ := by module
  let φ := (Complex.reCLM.toLinearMap.comp (rayleigh v)).toContinuousLinearMap
  have hheat : Continuous (heat L) := by
    let _ := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
    simp_rw [funext (heat_eq_exp hl)]
    exact NormedSpace.exp_continuous.comp ((continuous_neg).smul continuous_const)
  have hint : IntervalIntegrable (fun s ↦ heat L s ^ 2) volume 0 1 :=
    (hheat.pow 2).intervalIntegrable (μ := volume) (0 : ℝ) 1
  let Φ (i : Fin n) := φ.comp ((sandwich B).comp (sandwich (X i)))
  have hΦ (i : Fin n) (T : Mat d) : Φ i T = φ (B * (X i * T * X i) * B) := by
    simp only [Φ, ContinuousLinearMap.comp_apply, sandwich_apply]
  have hsq (i) (s : ℝ) : ‖op (heat L s * X i * B) v‖ ^ 2 = Φ i (heat L s ^ 2) := by
    rw [square_action, hΦ]
    change φ (star (heat L s * X i * B) * (heat L s * X i * B)) = _
    apply congrArg φ
    have hs : IsSelfAdjoint (heat L s) := IsSelfAdjoint.cfc
    simp only [star_mul, hs.star_eq, (hX i).star_eq, hb.star_eq, pow_two, mul_assoc]
  have hray := ray_mono hmat v
  have he (i) := (Φ i).intervalIntegral_comp_comm hint
  change (∑ i, ∫ s in (0 : ℝ)..1, ‖op (heat L s * X i * B) v‖ ^ 2) ≤ _
  simp_rw [hsq, he, hΦ]
  rw [← map_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  change φ (B * D * B) ≤ (2 * (1 + C)) * φ J
  change φ (B * D * B) ≤ φ ((2 * (1 + C)) • J) at hray
  simpa only [map_smul, smul_eq_mul] using hray

end
end SquareRootBoundary.FullPass
