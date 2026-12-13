module

public import FullPassEvolution
public import FullPassVariance

/-! # The Gaussian comparison operator and the energy for an arbitrary positive drift -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Energy MeasureTheory
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

def dampedGaussian {n d : ℕ} (L : Mat d) (X : Fin n → Mat d) : Mat d :=
  ∫ g, NormedSpace.exp (-L + Complex.I • gaussianSeries X g) ∂gaussianLaw n

theorem norm_damped_exp_le {d : ℕ} {L Z : Mat d} (hL : 0 ≤ L) (hZ : IsSelfAdjoint Z) :
    ‖NormedSpace.exp (-L + Complex.I • Z)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [evolution, one_smul, one_mul] using evolution_norm_le hL hZ v (t := 1) zero_le_one

theorem damped_exp_integrable {n d : ℕ} {L : Mat d} (hL : 0 ≤ L) {X : Fin n → Mat d}
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    Integrable (fun g ↦ NormedSpace.exp (-L + Complex.I • gaussianSeries X g)) (gaussianLaw n) := by
  have hcont : Continuous (gaussianSeries X) := by unfold gaussianSeries; fun_prop
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  apply Integrable.of_bound (NormedSpace.exp_continuous.comp
    (continuous_const.add (hcont.const_smul Complex.I))).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun g ↦ norm_damped_exp_le hL (gaussianSeries_selfAdjoint hX g)

theorem dampedGaussian_selfAdjoint {n d : ℕ} {L : Mat d} (hL : IsSelfAdjoint L) {X : Fin n → Mat d}
    (hX : ∀ i, IsSelfAdjoint (X i)) : IsSelfAdjoint (dampedGaussian L X) := by
  let F (g : Fin n → ℝ) := NormedSpace.exp (-L + Complex.I • gaussianSeries X g)
  have hmp : MeasurePreserving (fun g : Fin n → ℝ ↦ -g) (gaussianLaw n) (gaussianLaw n) :=
    measurePreserving_pi _ _ (f := fun (_ : Fin n) (a : ℝ) ↦ -a) (fun _ ↦ ⟨measurable_neg, by
      simpa only [neg_zero] using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))⟩)
  have hneg (g : Fin n → ℝ) : F (-g) = star (F g) := by
    have h : gaussianSeries X (-g) = -gaussianSeries X g := by
      simp only [gaussianSeries, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    simp only [F, NormedSpace.star_exp, star_add, star_neg, hL.star_eq, star_smul,
      (gaussianSeries_selfAdjoint hX g).star_eq, Complex.star_def, Complex.conj_I, neg_smul, h,
      smul_neg]
  change star (∫ g, F g ∂gaussianLaw n) = _
  calc
    _ = ∫ g, star (F g) ∂gaussianLaw n :=
      ((starL' ℝ (A := Mat d)).integral_comp_comm F).symm
    _ = ∫ g, F (-g) ∂gaussianLaw n := integral_congr_ae (Filter.Eventually.of_forall fun g ↦ (hneg g).symm)
    _ = _ := hmp.integral_comp (Homeomorph.neg (Fin n → ℝ)).measurableEmbedding F

/-- Inverse drift on the spectral subspace above one, extended by zero on the low subspace. -/
def highInverse {d : ℕ} (L : Mat d) : Mat d :=
  cfc (fun x : ℝ ↦ if 1 < x then x⁻¹ else 0) L

theorem spectral_weights {d : ℕ} {L : Mat d} (hL : 0 ≤ L) :
    0 ≤ lowProjection L + highInverse L ∧ lowProjection L + highInverse L ≤ 1 ∧
      lowProjection L * L * lowProjection L ≤ lowProjection L := by
  let χ (x : ℝ) : ℝ := if x ∈ Set.Icc (0 : ℝ) 1 then 1 else 0
  let ψ (x : ℝ) : ℝ := if 1 < x then x⁻¹ else 0
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ L) := L.finite_real_spectrum.continuousOn f
  have hl : IsSelfAdjoint L := .of_nonneg hL
  have hp := (lowProjection_spec hl).1
  refine ⟨add_nonneg hp.nonneg (cfc_nonneg fun x _ ↦ ?_), ?_, ?_⟩
  · split_ifs with h
    · exact inv_nonneg.mpr (by linarith)
    · exact le_rfl
  · change cfc χ L + cfc ψ L ≤ 1
    rw [← cfc_add L χ ψ (hc _) (hc _)]
    apply cfc_le_one
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hL hx
    by_cases hx1 : 1 < x
    · have hnot : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ (not_lt.mpr h.2) hx1
      simpa only [χ, ψ, ite_eq_right hnot, ite_eq_left hx1, zero_add] using inv_le_one_of_one_le₀ hx1.le
    · have hmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, le_of_not_gt hx1⟩
      simp only [χ, ψ, ite_eq_left hmem, ite_eq_right hx1, add_zero, le_refl]
  · let P := lowProjection L
    let B := P * L * P
    have hb : IsSelfAdjoint B := .of_nonneg (IsSelfAdjoint.conjugate_nonneg hL hp.isSelfAdjoint)
    have hsq := (hp.isSelfAdjoint.sub hb).sq_nonneg
    have hpB : P * B = B := by dsimp [B]; rw [← mul_assoc P (P * L), ← mul_assoc P P, hp.isIdempotentElem.eq]
    have hBp : B * P = B := by dsimp [B]; rw [mul_assoc _ P P, hp.isIdempotentElem.eq]
    have hid : (P - B) ^ 2 = (P - B) - B + B ^ 2 := by
      rw [pow_two, sub_mul, mul_sub, mul_sub, hpB, hBp, hp.isIdempotentElem.eq, pow_two]
      abel
    have hs := (lowProjection_spec hl).2.2
    change B ^ 2 ≤ P at hs
    change 0 ≤ (P - B) ^ 2 at hsq
    rw [hid] at hsq
    have hsum : 0 ≤ (P - B) + (P - B) := calc
      _ ≤ (P - B) - B + B ^ 2 := hsq
      _ ≤ (P - B) - B + P := add_le_add le_rfl hs
      _ = _ := by abel
    have hh := smul_le_smul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
    apply sub_nonneg.mp
    convert hh using 1 <;> module

/-- The four energy terms as one positive matrix. Its quadratic form is
the high component, low drift, low covariance, and inverse-weighted high covariance. -/
def driftEnergy {n d : ℕ} (L : Mat d) (X : Fin n → Mat d) : Mat d :=
  let P := lowProjection L
  1 - P + P * L * P + ∑ i, P * (X i * (P + highInverse L) * X i) * P

theorem driftEnergy_bounds {n d : ℕ} {L : Mat d} (hL : 0 ≤ L) {X : Fin n → Mat d}
    (hX : ∀ i, IsSelfAdjoint (X i)) {δ : ℝ} (hnorm : ∀ i, ‖X i‖ ≤ δ) :
    0 ≤ driftEnergy L X ∧ driftEnergy L X ≤ (1 + (n : ℝ) * δ ^ 2) • (1 : Mat d) := by
  let P := lowProjection L
  let W := P + highInverse L
  have hp := (lowProjection_spec (IsSelfAdjoint.of_nonneg hL)).1
  obtain ⟨hw, hw1, hb⟩ := spectral_weights hL
  have hi (i) : P * (X i * W * X i) * P ≤ δ ^ 2 • (1 : Mat d) := by
    have hs : X i ^ 2 ≤ δ ^ 2 • (1 : Mat d) := calc
      _ ≤ ‖X i ^ 2‖ • (1 : Mat d) := by
        simpa only [Algebra.algebraMap_eq_smul_one] using ((hX i).pow 2).le_algebraMap_norm_self
      _ ≤ _ := smul_le_smul_of_nonneg_right
        ((norm_pow_le' _ (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2))
        zero_le_one
    have hm : X i * W * X i ≤ X i ^ 2 := by
      simpa only [mul_one, pow_two] using IsSelfAdjoint.conjugate_le_conjugate hw1 (hX i)
    have hu := IsSelfAdjoint.conjugate_le_conjugate (hm.trans hs) hp.isSelfAdjoint
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hp.isIdempotentElem.eq] at hu
    exact hu.trans (smul_le_smul_of_nonneg_left hp.le_one (sq_nonneg δ))
  constructor
  · exact add_nonneg (add_nonneg (sub_nonneg.mpr hp.le_one)
      (IsSelfAdjoint.conjugate_nonneg hL hp.isSelfAdjoint)) (Finset.sum_nonneg fun i _ ↦
        IsSelfAdjoint.conjugate_nonneg (IsSelfAdjoint.conjugate_nonneg hw (hX i)) hp.isSelfAdjoint)
  · have h := add_le_add (add_le_add (le_refl (1 - P)) hb) (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hi i)
    simpa only [driftEnergy, P, W, sub_add_cancel, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, add_smul, one_smul] using h

end
end SquareRootBoundary.FullPass
