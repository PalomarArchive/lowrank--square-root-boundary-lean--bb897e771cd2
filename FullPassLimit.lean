module

public import FullPassDrift
public import SamplingComparison

/-! # Reduction of the sharp full-pass limit to the two uniform operator estimates -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Energy Expansion Filter Set
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

/-- The normalized shuffle and Gaussian operator are compared in the energy of the same drift. -/
def FiniteShuffleEstimate : Prop :=
  ∀ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ {n d : ℕ} (X : Fin n → Mat d) (δ : ℝ),
    (∀ i, IsSelfAdjoint (X i)) → (∀ i, ‖X i‖ ≤ δ) → 0 ≤ δ → δ ≤ 1 / 2 → n * δ ^ 2 ≤ C →
    let L := -∑ i, X i
    let D := shuffled n (fun i ↦ 1 + X i) - dampedGaussian L X
    let J := driftEnergy L X
    0 ≤ L → -((K * δ) • J) ≤ D ∧ D ≤ (K * δ) • J

/-- Uniform lower bounds for both Gaussian deficits, including arbitrary positive drift. -/
def GaussianDriftEstimate : Prop :=
  ∀ C > (0 : ℝ), ∀ q ∈ Ioo (0 : ℝ) (Real.pi ^ 2), ∃ k₁ > (0 : ℝ), ∃ k₂ > (0 : ℝ),
    ∀ {n d : ℕ} (L : Mat d) (X : Fin n → Mat d) (δ : ℝ),
    0 ≤ L → (∀ i, IsSelfAdjoint (X i)) → (∀ i, ‖X i‖ ≤ δ) → 0 ≤ δ → n * δ ^ 2 ≤ C →
    let P := lowProjection L
    let G := dampedGaussian L X
    (∑ i, (P * X i * P) ^ 2) ≤ q • (1 : Mat d) →
    k₁ • driftEnergy L X ≤ 1 - G ∧ k₂ • (1 : Mat d) ≤ 1 + G

theorem comparison_of_deficits {d : ℕ} {F G J : Mat d} (hF : IsSelfAdjoint F)
    {e a b B : ℝ} (he : 0 ≤ e) (hJ : 0 ≤ J) (hJ' : J ≤ B • (1 : Mat d))
    (hplus : a • J ≤ 1 - G) (hminus : b • (1 : Mat d) ≤ 1 + G)
    (hlo : -(e • J) ≤ F - G) (hhi : F - G ≤ e • J) (hea : e ≤ a) (heb : e * B ≤ b) :
    ‖F‖ ≤ 1 := by
  have hu := (hhi.trans (smul_le_smul_of_nonneg_right hea hJ)).trans hplus
  have h1 : F ≤ 1 := (sub_le_sub_iff_right G).mp hu
  have henergy : e • J ≤ b • (1 : Mat d) := calc
    _ ≤ e • (B • (1 : Mat d)) := smul_le_smul_of_nonneg_left hJ' he
    _ ≤ _ := by rw [smul_smul]; exact smul_le_smul_of_nonneg_right heb zero_le_one
  have hdiff : G - F ≤ e • J := by simpa only [neg_sub, neg_neg] using neg_le_neg hlo
  have hn : G - F ≤ 1 + G := (hdiff.trans henergy).trans hminus
  have hneg : -(1 : Mat d) ≤ F := by
    have h := sub_nonneg.mpr hn
    have eq : 1 + G - (G - F) = F - (-1) := by abel
    exact sub_nonneg.mp (eq ▸ h)
  simpa only [one_smul] using norm_le_of_order hF zero_le_one (by simpa using hneg) (by simpa using h1)

/-- A uniform comparison up to each subcritical constant and the simplex obstruction
determine the limit of the radius defined by the supremum over whole step intervals. -/
theorem radius_limit_of_subcritical
    (h : ∀ c ∈ Ioo (0 : ℝ) (2 * Real.pi), ∀ᶠ n : ℕ in atTop,
      ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), Comparison n n η) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * radius n n) atTop (𝓝 (2 * Real.pi)) :=
  tendsto_order.mpr ⟨fun _ ↦ scaled_radius_lower_of_comparison (by positivity) h,
    fun _ ↦ Simplex.full_pass_eventual_upper⟩

theorem normalize_updates {n d : ℕ} [Nonempty (Fin d)] (hn : 0 < n) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η < 1) {M : Fin n → Mat d} (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    let ρ := scale η M
    let γ := η / ρ
    let μ := sInf (spectrum ℝ (mean M))
    let X := fun i ↦ γ • (μ • (1 : Mat d) - M i)
    (∀ i, IsSelfAdjoint (X i)) ∧ (∀ i, ‖X i‖ ≤ γ) ∧ 0 ≤ -(∑ i, X i) ∧
      (∀ i, (1 : Mat d) + X i = ρ⁻¹ • step η M i) := by
  intro ρ γ μ X
  have hd : 0 < d := Fin.pos_iff_nonempty.mpr inferInstance
  have hρ : 0 < ρ := (sub_pos.mpr hη1).trans_le (scale_lower hn hη hη1 h1)
  have hγ : 0 ≤ γ := div_nonneg hη hρ.le
  have hH := mean_nonneg h0
  have hHs := IsSelfAdjoint.of_nonneg hH
  have least : IsLeast (spectrum ℝ (mean M)) μ :=
    (spectrum.isCompact (𝕜 := ℝ) _).isLeast_sInf
      ⟨_, CStarAlgebra.norm_mem_spectrum_of_nonneg (mean M) hH⟩
  have hμ₀ : 0 ≤ μ := spectrum_nonneg_of_nonneg hH least.1
  have hμ₁ : μ ≤ 1 := (CFC.le_one_iff (mean M) hHs).mp (mean_le_one hn h1) _ least.1
  have hμH : μ • (1 : Mat d) ≤ mean M := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_le_of_le_spectrum least.2 hHs
  have hμs := IsSelfAdjoint.smul (IsSelfAdjoint.all μ) (IsSelfAdjoint.one (Mat d))
  refine ⟨fun i ↦ IsSelfAdjoint.smul (IsSelfAdjoint.all γ) (hμs.sub (.of_nonneg (h0 i))),
    fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · have h := norm_le_of_order (hμs.sub (.of_nonneg (h0 i))) (r := 1) zero_le_one
    have hl := sub_le_sub (smul_nonneg hμ₀ (zero_le_one : (0 : Mat d) ≤ 1)) (h1 i)
    have hu := sub_le_sub (smul_le_smul_of_nonneg_right hμ₁ (zero_le_one : (0 : Mat d) ≤ 1)) (h0 i)
    have hdiff := h (by simpa using hl) (by simpa using hu)
    dsimp only [X]
    rw [norm_smul, Real.norm_of_nonneg hγ]
    exact mul_le_of_le_one_right hγ hdiff
  · have hs : -(∑ i, X i) = γ • ((n : ℝ) • (mean M - μ • 1)) := by
      simp only [X, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, sum_eq_smul_mean hn M,
        smul_sub]
      module
    rw [hs]
    exact smul_nonneg hγ (smul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hμH))
  · have hscale : ρ = 1 - η * μ := spectral_scale hn hd hη hη1.le h0 h1
    have he : 1 + γ * μ = ρ⁻¹ := by dsimp [γ]; field_simp; linarith
    change 1 + γ • (μ • 1 - M i) = ρ⁻¹ • (1 - η • M i)
    rw [smul_sub, smul_smul, smul_sub, smul_smul]
    have hcoef : ρ⁻¹ * η = γ := by dsimp [γ]; ring
    rw [hcoef, ← he, add_smul, one_smul]; abel

/-- Restore the positive normalization of every factor in a sampled product. -/
theorem unscale_shuffle {n d m : ℕ} {ρ : ℝ} {A B : Fin n → Mat d} (hρ : 0 < ρ)
    (hscale : ∀ i, B i = ρ⁻¹ • A i) (h : ‖shuffled m B‖ ≤ 1) : ‖shuffled m A‖ ≤ ρ^m := by
  have he : ρ^m • shuffled m B = shuffled m A := by
    rw [funext hscale, shuffled_smul, smul_smul, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_smul]
  rw [← he, norm_smul, Real.norm_of_nonneg (pow_nonneg hρ.le m)]
  exact mul_le_of_le_one_right (pow_nonneg hρ.le m) h

/-- Theorem 1.3 follows from the finite correction and the dimension-uniform drift estimate. -/
theorem full_pass_sharp_of_estimates (hfinite : FiniteShuffleEstimate) (hgap : GaussianDriftEstimate) :
    (∀ c ∈ Ioo (0 : ℝ) (2 * Real.pi), ∀ᶠ n : ℕ in atTop,
      ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), Comparison n n η) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt n * radius n n) atTop (𝓝 (2 * Real.pi)) := by
  suffices main : ∀ c ∈ Ioo (0 : ℝ) (2 * Real.pi), ∀ᶠ n : ℕ in atTop,
      ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), Comparison n n η from
    ⟨main, radius_limit_of_subcritical main⟩
  intro c hc
  obtain ⟨q, hq, C, hC, hscale⟩ := subcritical_budgets hc.1 hc.2
  obtain ⟨K, hK, hf⟩ := hfinite C hC
  obtain ⟨a, ha, b, hb, hg⟩ := hgap C hC q hq
  let ε := min (1 / 2 : ℝ) (min (a / K) (b / (K * (1 + C))))
  have he : 0 < ε := by dsimp [ε]; positivity
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hscale ε he, hs.eventually_gt_atTop c, eventually_ge_atTop 1] with n hn hcn hn₁
  intro η hη d M h0 h1
  cases isEmpty_or_nonempty (Fin d) with
  | inl _ =>
    rw [Subsingleton.elim (shuffled n (step η M)) 0, norm_zero]
    positivity
  | inr _ =>
    let ρ := scale η M
    let γ := η / ρ
    let μ := sInf (spectrum ℝ (mean M))
    let X := fun i ↦ γ • (μ • (1 : Mat d) - M i)
    let L := -∑ i, X i
    let F := shuffled n (fun i ↦ 1 + X i)
    have hη1 : η < 1 := hη.2.trans_lt ((div_lt_one (hc.1.trans hcn)).mpr hcn)
    have hρlo : 1 - η ≤ ρ := scale_lower (by omega) hη.1 hη1 h1
    obtain ⟨hρ, hγε, hγC, hγq⟩ := hn η hη ρ hρlo
    have hγ : 0 ≤ γ := div_nonneg hη.1 hρ.le
    obtain ⟨hX, hXnorm, hL, hstep⟩ := normalize_updates (by omega : 0 < n) hη.1 hη1 h0 h1
    have hQ := low_covariance_le (by omega : 0 < n) h0 h1 γ μ
    have hp := (lowProjection_spec (IsSelfAdjoint.of_nonneg hL)).1
    have hQc : (∑ i, (lowProjection L * X i * lowProjection L) ^ 2) ≤ q • (1 : Mat d) :=
      (hQ.trans (smul_le_smul_of_nonneg_right hγq hp.nonneg)).trans
        (smul_le_smul_of_nonneg_left hp.le_one hq.1.le)
    obtain ⟨hplus, hminus⟩ := hg L X γ hL hX hXnorm hγ hγC hQc
    obtain ⟨hlo, hhi⟩ := hf X γ hX hXnorm hγ (hγε.trans (min_le_left ..)) hγC hL
    have hsmall := hγε.trans (min_le_right ..)
    have hea : K * γ ≤ a := by
      simpa only [mul_comm] using (le_div_iff₀ hK).mp (hsmall.trans (min_le_left ..))
    have heb : K * γ * (1 + C) ≤ b := by
      have h := (le_div_iff₀ (mul_pos hK (by linarith : 0 < 1 + C))).mp (hsmall.trans (min_le_right ..))
      linarith only [h]
    obtain ⟨hJ, hJ'⟩ := driftEnergy_bounds hL hX hXnorm
    have hB := hJ'.trans (smul_le_smul_of_nonneg_right (add_le_add le_rfl hγC)
      (zero_le_one : (0 : Mat d) ≤ 1))
    have hF : ‖F‖ ≤ 1 := comparison_of_deficits
      (shuffled_selfAdjoint _ (fun i ↦ (.one _ : IsSelfAdjoint (1 : Mat d)).add (hX i)))
      (mul_nonneg hK.le hγ) hJ hB hplus hminus hlo hhi hea heb
    exact unscale_shuffle hρ hstep hF

end
end SquareRootBoundary.FullPass
