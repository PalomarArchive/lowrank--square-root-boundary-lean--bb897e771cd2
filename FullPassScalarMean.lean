module

public import FullPassFlatCorrection
public import FullPassLimit

/-! # The sharp uniform full-pass constant for families with scalar arithmetic mean -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Energy Expansion Filter Set
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

/-- Full-pass comparison for every family whose arithmetic mean is a scalar matrix. -/
def ScalarMeanComparison (n : ℕ) (η : ℝ) : Prop :=
  ∀ (d : ℕ) (M : Fin n → Mat d), (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) →
    (∃ t : ℝ, mean M = t • 1) → ‖shuffled n (step η M)‖ ≤ ‖mean (step η M)‖^n

def scalarMeanRadius (n : ℕ) : ℝ :=
  sSup {r ∈ Icc (0 : ℝ) 1 | ∀ η ∈ Icc 0 r, ScalarMeanComparison n η}

/-- The full subcritical interval for arbitrary dimension and noncommuting Hessians
with scalar mean. All estimates in this theorem are proved without operator hypotheses. -/
theorem scalar_mean_subcritical {c : ℝ} (hc : 0 < c) (hcπ : c < 2*Real.pi) :
    ∀ᶠ n : ℕ in atTop, ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), ScalarMeanComparison n η := by
  obtain ⟨q, hq, C, hC, hscale⟩ := subcritical_budgets hc hcπ
  obtain ⟨a, ha, b, hb, hg⟩ := gaussian_cosine_gaps hq.1.le hq.2
  let K := 4 * Real.exp (2*C)
  have hK : 0 < K := by dsimp [K]; positivity
  let ε := min (1/2 : ℝ) (min (a/K) (b/(K*q)))
  have hqpos := hq.1
  have he : 0 < ε := by dsimp [ε]; positivity
  have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hscale ε he, hsq.eventually_gt_atTop c, eventually_ge_atTop 1] with n hn hcn hn₁
  intro η hη d M h0 h1 hm
  rcases eq_or_lt_of_le hη.1 with rfl | hηp
  · exact comparison_zero hn₁ le_rfl d M h0 h1
  cases isEmpty_or_nonempty (Fin d) with
  | inl _ =>
    rw [Subsingleton.elim (shuffled n (step η M)) 0, norm_zero]
    positivity
  | inr _ =>
    let μ := sInf (spectrum ℝ (mean M))
    obtain ⟨s, hs⟩ := hm
    have hμ : μ = s := by
      dsimp [μ]
      rw [hs, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq, csInf_singleton]
    let ρ := scale η M
    let γ := η/ρ
    let X := fun i ↦ γ • (μ • (1 : Mat d) - M i)
    have hη1 := hη.2.trans_lt ((div_lt_one (hc.trans hcn)).mpr hcn)
    obtain ⟨hρ, hγε, hγC, hγq⟩ := hn η hη ρ (scale_lower hn₁ hη.1 hη1 h1)
    have hγ : 0 < γ := div_pos hηp hρ
    obtain ⟨hX, hnorm, _, hstep⟩ := normalize_updates hn₁ hη.1 hη1 h0 h1
    have hcent : ∑ i, X i = 0 := by
      simp only [X, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, sum_eq_smul_mean hn₁ M, hs, hμ]
      rw [smul_comm s (n : ℝ), sub_self, smul_zero]
    have hP : lowProjection (0 : Mat d) = 1 := by rw [lowProjection, cfc_apply_zero]; simp
    have hQ := low_covariance_le hn₁ h0 h1 γ μ
    change (∑ i, (lowProjection (-∑ j, X j) * X i * lowProjection (-∑ j, X j))^2) ≤
      _ • lowProjection (-∑ j, X j) at hQ
    simp only [hcent, neg_zero, hP, one_mul, mul_one] at hQ
    have hqc := hQ.trans (smul_le_smul_of_nonneg_right hγq (zero_le_one : (0 : Mat d) ≤ 1))
    obtain ⟨hp, hm⟩ := hg X hX hqc
    rw [← dampedGaussian_zero X hX] at hp hm
    obtain ⟨hlo, hhi⟩ := zero_drift_finite_correction hn₁ hcent hX hγ
      (hγε.trans (min_le_left ..)) hγC hnorm
    have hsmall := hγε.trans (min_le_right ..)
    have hplus : K * γ ≤ a := by
      simpa only [mul_comm] using (le_div_iff₀ hK).mp (hsmall.trans (min_le_left ..))
    have hminus : K * γ * q ≤ b := by
      have h := (le_div_iff₀ (mul_pos hK hq.1)).mp (hsmall.trans (min_le_right ..))
      linarith only [h]
    have hF := comparison_of_deficits (shuffled_selfAdjoint (m := n) (fun i ↦ 1 + X i)
      (fun i ↦ (IsSelfAdjoint.one _).add (hX i))) (e := K*γ) (mul_nonneg hK.le hγ.le)
      (Finset.sum_nonneg fun i _ ↦ (hX i).sq_nonneg) hqc hp hm hlo hhi hplus hminus
    exact unscale_shuffle hρ hstep hF

private theorem simplex_mean {n : ℕ} (hn : 0 < n) :
    mean (Simplex.hessian (n := n)) = (1/2 : ℝ) • 1 := by
  simp only [mean, Simplex.hessian, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Simplex.swap_sum hn, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  field_simp

/-- At every n ≥ 16 the critical interval already contains a strict finite-dimensional
violation, witnessed by Hessians with mean exactly I/2. -/
theorem critical_interval_failure {n : ℕ} (hn : 16 ≤ n) :
    ∃ η ∈ Ioo (0 : ℝ) (2 * Real.pi / Real.sqrt n), ∃ M : Fin n → Mat n,
      (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧ mean M = (1/2 : ℝ) • 1 ∧
        ‖mean (step η M)‖ ^ n < ‖shuffled n (step η M)‖ := by
  let θ := Real.pi / n
  have hp : 0 < θ := by dsimp [θ]; positivity
  have hu : θ < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (show 2 < n by omega))
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two hp hu
  have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hη : 0 < Simplex.angleRate n θ := by unfold Simplex.angleRate Simplex.rate; positivity
  refine ⟨Simplex.angleRate n θ, ⟨hη, ?_⟩, Simplex.hessian, Simplex.hessian_admissible (by omega),
    simplex_mean (by omega), (Simplex.half_turn_witness (by omega : 3 ≤ n) (le_refl n)).2⟩
  apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt (n : ℝ))).mpr
  simpa only [mul_comm] using Simplex.full_pass_witness_below_endpoint hn

/-- The same simplex family has scalar mean and witnesses sharpness within this class. -/
theorem scalar_mean_radius_limit :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * scalarMeanRadius n) atTop (𝓝 (2*Real.pi)) := by
  apply tendsto_order.mpr
  refine ⟨fun _ ha ↦ scaled_interval_lower (P := ScalarMeanComparison) (by positivity)
    (fun _ h ↦ scalar_mean_subcritical h.1 h.2) ha, ?_⟩
  intro b hb
  filter_upwards [Simplex.full_pass_witness_limit.eventually_lt_const hb,
    eventually_ge_atTop 3] with n hn hn₃
  let θ := Real.pi / n
  let η := Simplex.angleRate n θ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hlt : θ < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (show 2 < n by omega))
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hlt
  have hη : 0 ≤ η := by dsimp [η, Simplex.angleRate, Simplex.rate]; positivity
  have hr : scalarMeanRadius n ≤ η := by
    apply Real.sSup_le _ hη
    intro r h
    by_contra! hh
    have hgood := h.2 η ⟨hη, hh.le⟩ n Simplex.hessian
      (fun i ↦ (Simplex.hessian_admissible (by omega) i).1)
      (fun i ↦ (Simplex.hessian_admissible (by omega) i).2) ⟨_, simplex_mean (by omega)⟩
    exact (Simplex.half_turn_witness hn₃ (le_refl n)).2.not_ge hgood
  exact (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)).trans_lt hn

end
end SquareRootBoundary.FullPass
