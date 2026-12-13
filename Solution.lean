module

public import SquareRootBoundary

/-! # Proofs of the Palomar learning-rate statements -/

@[expose] public section
namespace ShuffledRate
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
open Filter Set
noncomputable section

/-- Complex matrices with the Euclidean operator norm. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Arithmetic mean of the update matrices. -/
def mean {n d : ℕ} (A : Fin n → Mat d) : Mat d := (n : ℝ)⁻¹ • ∑ i, A i

/-- Uniform average of all ordered samples of length `m` without replacement.
Time runs from right to left in each matrix product. -/
def shuffled {n d : ℕ} (m : ℕ) (A : Fin n → Mat d) : Mat d :=
  (Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ •
    ∑ f : Fin m ↪ Fin n, ((List.ofFn f).reverse.map A).prod

/-- Component update with learning rate `η`. -/
def step {n d : ℕ} (η : ℝ) (M : Fin n → Mat d) (i : Fin n) : Mat d := 1 - η • M i

/-- The universal radius, requiring the comparison at every smaller nonnegative step. -/
def radius (m n : ℕ) : ℝ :=
  sSup {r ∈ Icc (0 : ℝ) 1 | ∀ η ∈ Icc 0 r, ∀ (d : ℕ) (M : Fin n → Mat d),
    (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) →
    ‖shuffled m (step η M)‖ ≤ ‖mean (step η M)‖ ^ m}

/-- The universal full-pass radius restricted to component Hessians with scalar mean. -/
def scalarMeanRadius (n : ℕ) : ℝ :=
  sSup {r ∈ Icc (0 : ℝ) 1 | ∀ η ∈ Icc 0 r, ∀ (d : ℕ) (M : Fin n → Mat d),
    (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) → (∃ t : ℝ, mean M = t • 1) →
    ‖shuffled n (step η M)‖ ≤ ‖mean (step η M)‖ ^ n}

/-- Learning rate giving a specified rotation angle in the regular-simplex construction. -/
def angleRate (n : ℕ) (θ : ℝ) : ℝ :=
  let β := Real.sqrt ((n : ℝ) - 1) * Real.tan θ
  2 * β / (1 + β)

/-- Theorem 1.1, including both Loewner bounds and the operator norm comparison. -/
theorem sampling_comparison {m n d : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {η : ℝ} (hη : 0 ≤ η) (hstep : η ≤ Real.sqrt n / (3 * m + Real.sqrt n))
    {M : Fin n → Mat d} (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    let A := step η M
    let ρ := ‖mean A‖
    (-((ρ ^ m / 9) • (1 : Mat d)) ≤ shuffled m A ∧
      shuffled m A ≤ ρ ^ m • 1 ∧ ‖shuffled m A‖ ≤ ρ ^ m) :=
  SquareRootBoundary.sampling_comparison hn hm hmn hη hstep h0 h1

/-- The scale in Theorem 1.1 is one minus the step size times the smallest eigenvalue. -/
theorem spectral_scale {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {η : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1) {M : Fin n → Mat d}
    (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    ‖mean (step η M)‖ = 1 - η * sInf (spectrum ℝ (mean M)) :=
  SquareRootBoundary.spectral_scale hn hd hη hη' h0 h1

/-- The uniform two-sided partial-pass inequalities in (12). -/
theorem partial_radius_bounds {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.sqrt n / (3 * ((m : ℝ) + Real.sqrt n)) ≤ radius m n ∧
    radius m n ≤ min 1 (8 * Real.sqrt n / ((m : ℝ) + Real.sqrt n)) :=
  SquareRootBoundary.partial_radius_bounds hn hm hmn

/-- The explicit finite full-pass bounds in (13). -/
theorem full_radius_bounds {n : ℕ} (hn : 16 ≤ n) :
    1 / (3 * Real.sqrt n + 1) ≤ radius n n ∧
    radius n n ≤ angleRate n (Real.pi / n) :=
  SquareRootBoundary.full_radius_bounds hn

/-- Exact radius for one or two component updates. -/
theorem short_pass_radius {m n : ℕ} (hm : 1 ≤ m) (hm2 : m ≤ 2) (hmn : m ≤ n) :
    radius m n = 1 :=
  SquareRootBoundary.radius_short hm hm2 hmn

/-- Proposition 3.1, including the learning rate, witness dimension, and strict violation. -/
theorem simplex_counterexample {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hb : Real.sqrt ((n : ℝ) - 1) * Real.tan (Real.pi / m) ≤ 1) :
    let θ := Real.pi / m
    let η := angleRate n θ
    η ∈ Ioc 0 1 ∧ ∃ M : Fin n → Mat n, (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧
      (Real.cos θ)⁻¹ ^ m * ‖mean (step η M)‖ ^ m ≤ ‖shuffled m (step η M)‖ ∧
      ‖mean (step η M)‖ ^ m < ‖shuffled m (step η M)‖ := by
  let θ := Real.pi / (m : ℝ)
  let β := Real.sqrt ((n : ℝ) - 1) * Real.tan θ
  have hm' : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hlt : θ < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) hm'
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hlt
  have hbpos : 0 < β := by dsimp [β]; positivity
  refine ⟨⟨by change 0 < 2 * β / (1 + β); positivity, ?_⟩,
    SquareRootBoundary.Simplex.hessian,
    SquareRootBoundary.Simplex.hessian_admissible (by omega), ?_, ?_⟩
  · change 2 * β / (1 + β) ≤ 1
    apply (div_le_one (by positivity)).mpr
    change β ≤ 1 at hb
    linarith
  · exact (SquareRootBoundary.Simplex.half_turn hm hmn).1
  · apply SquareRootBoundary.Simplex.hessian_fails (by omega) hmn ht.le
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have h1 : Real.cos θ < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
        (show θ ≤ Real.pi by linarith [Real.pi_pos]) hθ
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hmt : (m : ℝ) * θ = Real.pi := by dsimp [θ]; field_simp
    rw [SquareRootBoundary.Simplex.phase_tan m θ hc.ne', hmt, Real.cos_pi, neg_div,
      abs_neg, abs_of_pos (by positivity)]
    exact (one_lt_div (pow_pos hc m)).mpr (pow_lt_one₀ hc.le h1 (by omega))

/-- A strict full-pass violation within the allowed step range for every n ≥ 16. -/
theorem full_pass_counterexample {n : ℕ} (hn : 16 ≤ n) :
    let θ := Real.pi / n
    let η := angleRate n θ
    η ∈ Ioc 0 1 ∧ ∃ M : Fin n → Mat n, (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧
      (Real.cos θ)⁻¹ ^ n * ‖mean (step η M)‖ ^ n ≤ ‖shuffled n (step η M)‖ ∧
      ‖mean (step η M)‖ ^ n < ‖shuffled n (step η M)‖ :=
  simplex_counterexample (by omega) le_rfl (SquareRootBoundary.Simplex.full_half_turn_feasible hn)

/-- The uniform upper bound in Theorem 1.2, equation (12). -/
theorem universal_radius_upper {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    radius m n ≤ min 1 (8 * Real.sqrt n / ((m : ℝ) + Real.sqrt n)) :=
  SquareRootBoundary.Simplex.radius_upper hn hm hmn

/-- A finite-population upper bound at the first negative simplex-axis crossing. -/
theorem first_axis_crossing {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∃! θ, θ ∈ Ioo (Real.pi / (2 * m)) (Real.pi / (m + 1 : ℝ)) ∧
      Real.cos ((m : ℝ) * θ) / Real.cos θ ^ m = -1 ∧ radius m n ≤ angleRate n θ :=
  SquareRootBoundary.Simplex.first_crossing hm hmn

/-- The lower half of (59) for every constant below one third. -/
theorem full_pass_asymptotic_lower {c : ℝ} (hc : c < 1 / 3) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * radius n n :=
  SquareRootBoundary.full_pass_eventual_lower hc

/-- The asymptotic full-pass upper bound in (59), for every constant strictly above 2π. -/
theorem full_pass_asymptotic_upper {c : ℝ} (hc : 2 * Real.pi < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n * radius n n < c :=
  SquareRootBoundary.Simplex.full_pass_eventual_upper hc

/-- A larger unconditional constant obtained by summing even and odd centered degrees. -/
theorem improved_full_pass_asymptotic_lower {c : ℝ} (hc : c < Real.sqrt ((5 - Real.sqrt 17) / 4)) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * radius n n :=
  SquareRootBoundary.FullPass.scaled_radius_lower hc

/-- Two uniform spectral gaps for the cosine of a Hermitian Gaussian series. -/
theorem gaussian_cosine_gaps {q : ℝ} (hq : 0 ≤ q) (hqπ : q < Real.pi ^ 2) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n d : ℕ} (Y : Fin n → Mat d),
      (∀ i, IsSelfAdjoint (Y i)) → (∑ i, Y i ^ 2) ≤ q • (1 : Mat d) →
      let G := ∫ x : Fin n → ℝ, cfc Real.cos (∑ i, x i • Y i)
        ∂MeasureTheory.Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)
      a • (∑ i, Y i ^ 2) ≤ 1 - G ∧ b • (1 : Mat d) ≤ 1 + G :=
  SquareRootBoundary.FullPass.gaussian_cosine_gaps hq hqπ

/-- A finite, dimension-independent full-pass guarantee from the centered expansion. -/
theorem full_pass_finite_lower {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (hs : η ≤ let a := Real.sqrt ((5 - Real.sqrt 17) / 4); a / (Real.sqrt n + 2 + a)) :
    ∀ (d : ℕ) (M : Fin n → Mat d), (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) →
      ‖shuffled n (step η M)‖ ≤ ‖mean (step η M)‖ ^ n :=
  SquareRootBoundary.FullPass.comparison_finite_parity hn hη hs

/-- The full subcritical interval and exact sharp limit for noncommuting families with scalar mean. -/
theorem scalar_mean_full_pass_sharp :
    (∀ c ∈ Ioo (0 : ℝ) (2 * Real.pi), ∀ᶠ n : ℕ in atTop,
      ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), ∀ (d : ℕ) (M : Fin n → Mat d),
      (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) → (∃ t : ℝ, mean M = t • 1) →
        ‖shuffled n (step η M)‖ ≤ ‖mean (step η M)‖ ^ n) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt n * scalarMeanRadius n) atTop (𝓝 (2 * Real.pi)) :=
  ⟨fun _ h ↦ SquareRootBoundary.FullPass.scalar_mean_subcritical h.1 h.2,
    SquareRootBoundary.FullPass.scalar_mean_radius_limit⟩

/-- Every population size at least sixteen has a strict simplex violation inside the critical interval. -/
theorem critical_interval_failure {n : ℕ} (hn : 16 ≤ n) :
    ∃ η ∈ Ioo (0 : ℝ) (2 * Real.pi / Real.sqrt n), ∃ M : Fin n → Mat n,
      (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧ mean M = (1/2 : ℝ) • 1 ∧
        ‖mean (step η M)‖ ^ n < ‖shuffled n (step η M)‖ :=
  SquareRootBoundary.FullPass.critical_interval_failure hn

end
end ShuffledRate
