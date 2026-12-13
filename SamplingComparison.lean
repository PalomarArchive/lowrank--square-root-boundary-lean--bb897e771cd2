module

public import RelativeRemainder
public import LearningRate
public import SharpRadius

/-! # Dimension-independent learning-rate bounds for shuffled updates -/

@[expose] public section
namespace SquareRootBoundary
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
open Energy Expansion
open Filter Set
noncomputable section

/-- Theorem 1.1, in the complex operator norm and the Loewner order. -/
theorem sampling_comparison {m n d : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {η : ℝ} (hη : 0 ≤ η) (hstep : η ≤ Real.sqrt n / (3 * m + Real.sqrt n))
    {M : Fin n → Mat d} (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    let A := step η M
    let ρ := ‖mean A‖
    (-((ρ ^ m / 9) • (1 : Mat d)) ≤ shuffled m A ∧
      shuffled m A ≤ ρ ^ m • 1 ∧ ‖shuffled m A‖ ≤ ρ ^ m) := by
  have hn0 : 0 < n := by omega
  obtain ⟨hη', hΘ⟩ := rate_budget (by omega : 0 < m) hn0 hη hstep
  by_cases hm1 : m = 1
  · subst m
    simp only [shuffled_one, pow_one]
    have hg := mean_nonneg (steps_nonneg hη hη'.le h1)
    have hu := (IsSelfAdjoint.of_nonneg hg).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at hu
    exact ⟨(neg_nonpos.mpr (smul_nonneg (by positivity) zero_le_one)).trans hg, hu, le_rfl⟩
  have hm2 : 2 ≤ m := by omega
  apply sampling_of_remainder hm2 hmn hη hstep h0 h1
  cases isEmpty_or_nonempty (Fin d) with
  | inl _ => exact ⟨le_of_eq (Subsingleton.elim _ _), le_of_eq (Subsingleton.elim _ _)⟩
  | inr _ =>
    obtain ⟨hb, hb', hx, hδ⟩ := normalization_bounds hn0 hη hη' h0 h1
    exact relative_remainder hm2 hmn hb hb' (div_nonneg hη (sub_nonneg.mpr hη'.le)) hx hδ
      (centered_sum hn0 η M) hΘ

/-- The actual sufficient step in Theorem 1.1 is a lower bound on the universal radius. -/
theorem radius_lower {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.sqrt n / (3 * m + Real.sqrt n) ≤ radius m n := by
  let r := Real.sqrt n / (3 * m + Real.sqrt n)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' := (rate_budget (by omega : 0 < m) (by omega : 0 < n) hr (le_rfl : r ≤ r)).1
  apply le_csSup (show BddAbove _ from ⟨1, fun a ha ↦ ha.1.2⟩)
  refine ⟨⟨hr, hr'.le⟩, fun η hη d M h0 h1 ↦ ?_⟩
  exact (sampling_comparison hn hm hmn hη.1 hη.2 h0 h1).2.2

/-- Theorem 1.2, the uniform two-sided order estimate for every partial pass. -/
theorem partial_radius_bounds {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.sqrt n / (3 * ((m : ℝ) + Real.sqrt n)) ≤ radius m n ∧
    radius m n ≤ min 1 (8 * Real.sqrt n / ((m : ℝ) + Real.sqrt n)) := by
  refine ⟨(le_trans ?_ (radius_lower hn hm hmn)), Simplex.radius_upper hn hm hmn⟩
  have h : (0 : ℝ) < 3 * m + Real.sqrt n := by positivity
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) h
  linarith [Real.sqrt_nonneg (n : ℝ)]

/-- The finite full-pass bracket (13), using the explicit half-turn learning rate. -/
theorem full_radius_bounds {n : ℕ} (hn : 16 ≤ n) :
    1 / (3 * Real.sqrt n + 1) ≤ radius n n ∧
    radius n n ≤ Simplex.angleRate n (Real.pi / n) := by
  refine ⟨?_, (Simplex.half_turn (by omega : 3 ≤ n) (le_rfl : n ≤ n)).2.2⟩
  have hs : 0 < Real.sqrt (n : ℝ) := by positivity
  have he : 1 / (3 * Real.sqrt n + 1) =
      Real.sqrt n / (3 * n + Real.sqrt n) := by
    field_simp
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [he]
  exact radius_lower (by omega) (by omega) le_rfl

/-- The contraction scale equals the affine function of the smallest eigenvalue in Theorem 1.1. -/
theorem spectral_scale {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {η : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1) {M : Fin n → Mat d}
    (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    ‖mean (step η M)‖ = 1 - η * sInf (spectrum ℝ (mean M)) := by
  let : NeZero d := ⟨by omega⟩
  let H := mean M
  let G := mean (step η M)
  have hH : 0 ≤ H := mean_nonneg h0
  have hself : IsSelfAdjoint H := .of_nonneg hH
  have hG : 0 ≤ G := mean_nonneg (steps_nonneg hη hη' h1)
  have hformula : cfc (fun x : ℝ ↦ 1 - η * x) H = G := by
    rw [cfc_sub (fun _ : ℝ ↦ 1) (fun x : ℝ ↦ η * x) H, cfc_const (1 : ℝ) H hself, cfc_const_mul_id η H hself, map_one]
    exact (mean_step hn η M).symm
  have him : spectrum ℝ G = (fun x : ℝ ↦ 1 - η * x) '' spectrum ℝ H := by
    rw [← hformula, cfc_map_spectrum (fun x : ℝ ↦ 1 - η * x) H hself]
  have hleast : IsLeast (spectrum ℝ H) (sInf (spectrum ℝ H)) :=
    (spectrum.isCompact (𝕜 := ℝ) H).isLeast_sInf
      ⟨‖H‖, CStarAlgebra.norm_mem_spectrum_of_nonneg H hH⟩
  have htop := CStarAlgebra.norm_mem_spectrum_of_nonneg G hG
  rw [him] at htop
  obtain ⟨x, hx, he⟩ := htop
  change ‖G‖ = 1 - η * sInf (spectrum ℝ H)
  apply le_antisymm
  · rw [← he]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hleast.2 hx) hη) 1
  · have hmem : (1 - η * sInf (spectrum ℝ H)) ∈ spectrum ℝ G := by
      rw [him]
      exact ⟨_, hleast.1, rfl⟩
    exact (Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem hmem)

/-- Interval comparison for all positive coefficients below a threshold gives the
corresponding eventual strict lower bounds on the scaled universal radius. -/
theorem scaled_interval_lower {P : ℕ → ℝ → Prop} {b : ℝ} (hb : 0 < b)
    (h : ∀ c ∈ Ioo (0 : ℝ) b, ∀ᶠ n : ℕ in atTop,
      ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), P n η) {a : ℝ} (ha : a < b) :
    ∀ᶠ n : ℕ in atTop, a < Real.sqrt n * sSup {r ∈ Icc (0 : ℝ) 1 | ∀ η ∈ Icc 0 r, P n η} := by
  obtain ⟨c, hc, hcb⟩ := exists_between (max_lt ha hb)
  have hc0 := (le_max_right a 0).trans_lt hc
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h c ⟨hc0, hcb⟩, hs.eventually_ge_atTop c] with n hn hnc
  have hs' := hc0.trans_le hnc
  have hrad : c / Real.sqrt n ≤ sSup {r ∈ Icc (0 : ℝ) 1 | ∀ η ∈ Icc 0 r, P n η} := by
    apply le_csSup (show BddAbove _ from ⟨1, fun r hr ↦ hr.1.2⟩)
    exact ⟨⟨div_nonneg hc0.le hs'.le, (div_le_one hs').mpr hnc⟩, hn⟩
  exact ((le_max_left a 0).trans_lt hc).trans_le
    (by simpa only [mul_comm] using (div_le_iff₀ hs').mp hrad)

theorem scaled_radius_lower_of_comparison {b : ℝ} (hb : 0 < b)
    (h : ∀ c ∈ Ioo (0 : ℝ) b, ∀ᶠ n : ℕ in atTop,
      ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), Comparison n n η) {a : ℝ} (ha : a < b) :
    ∀ᶠ n : ℕ in atTop, a < Real.sqrt n * radius n n :=
  scaled_interval_lower hb h ha

/-- Asymptotic lower half of (59) for the universal full-pass radius. -/
theorem full_pass_eventual_lower {c : ℝ} (hc : c < 1 / 3) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * radius n n := by
  have hs := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (3 + (Real.sqrt n)⁻¹)) atTop (𝓝 ((1 : ℝ) / 3)) := by
    have hden := (tendsto_const_nhds (x := (3 : ℝ))).add hi
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
    rw [add_zero] at h
    exact h.congr (fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 16, hlim.eventually_const_lt hc] with n hn h
  apply h.trans_le
  have hp : 0 < Real.sqrt (n : ℝ) := by positivity
  calc 1 / (3 + (Real.sqrt n)⁻¹) = Real.sqrt n * (1 / (3 * Real.sqrt n + 1)) := by
         field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left (full_radius_bounds hn).1 hp.le

end
end SquareRootBoundary
