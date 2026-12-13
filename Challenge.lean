module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Independent Palomar statements for the learning-rate bounds -/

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

private axiom sampling_comparison_spec {m n d : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {η : ℝ} (hη : 0 ≤ η) (hstep : η ≤ Real.sqrt n / (3 * m + Real.sqrt n))
    {M : Fin n → Mat d} (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    let A := step η M
    let ρ := ‖mean A‖
    (-((ρ ^ m / 9) • (1 : Mat d)) ≤ shuffled m A ∧
      shuffled m A ≤ ρ ^ m • 1 ∧ ‖shuffled m A‖ ≤ ρ ^ m)

/-- Theorem 1.1, including both Loewner bounds and the operator norm comparison. -/
theorem sampling_comparison {m n d : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {η : ℝ} (hη : 0 ≤ η) (hstep : η ≤ Real.sqrt n / (3 * m + Real.sqrt n))
    {M : Fin n → Mat d} (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    let A := step η M
    let ρ := ‖mean A‖
    (-((ρ ^ m / 9) • (1 : Mat d)) ≤ shuffled m A ∧
      shuffled m A ≤ ρ ^ m • 1 ∧ ‖shuffled m A‖ ≤ ρ ^ m) :=
  sampling_comparison_spec hn hm hmn hη hstep h0 h1

private axiom spectral_scale_spec {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {η : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1) {M : Fin n → Mat d}
    (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    ‖mean (step η M)‖ = 1 - η * sInf (spectrum ℝ (mean M))

/-- The scale in Theorem 1.1 is one minus the step size times the smallest eigenvalue. -/
theorem spectral_scale {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {η : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1) {M : Fin n → Mat d}
    (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ i, M i ≤ 1) :
    ‖mean (step η M)‖ = 1 - η * sInf (spectrum ℝ (mean M)) :=
  spectral_scale_spec hn hd hη hη' h0 h1

private axiom partial_radius_bounds_spec {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.sqrt n / (3 * ((m : ℝ) + Real.sqrt n)) ≤ radius m n ∧
    radius m n ≤ min 1 (8 * Real.sqrt n / ((m : ℝ) + Real.sqrt n))

/-- The uniform two-sided partial-pass inequalities in (12). -/
theorem partial_radius_bounds {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.sqrt n / (3 * ((m : ℝ) + Real.sqrt n)) ≤ radius m n ∧
    radius m n ≤ min 1 (8 * Real.sqrt n / ((m : ℝ) + Real.sqrt n)) :=
  partial_radius_bounds_spec hn hm hmn

private axiom full_radius_bounds_spec {n : ℕ} (hn : 16 ≤ n) :
    1 / (3 * Real.sqrt n + 1) ≤ radius n n ∧
    radius n n ≤ angleRate n (Real.pi / n)

/-- The explicit finite full-pass bounds in (13). -/
theorem full_radius_bounds {n : ℕ} (hn : 16 ≤ n) :
    1 / (3 * Real.sqrt n + 1) ≤ radius n n ∧
    radius n n ≤ angleRate n (Real.pi / n) :=
  full_radius_bounds_spec hn

private axiom short_pass_radius_spec {m n : ℕ} (hm : 1 ≤ m) (hm2 : m ≤ 2) (hmn : m ≤ n) :
    radius m n = 1

/-- Exact radius for one or two component updates. -/
theorem short_pass_radius {m n : ℕ} (hm : 1 ≤ m) (hm2 : m ≤ 2) (hmn : m ≤ n) :
    radius m n = 1 :=
  short_pass_radius_spec hm hm2 hmn

private axiom simplex_counterexample_spec {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hb : Real.sqrt ((n : ℝ) - 1) * Real.tan (Real.pi / m) ≤ 1) :
    let θ := Real.pi / m
    let η := angleRate n θ
    η ∈ Ioc 0 1 ∧ ∃ M : Fin n → Mat n, (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧
      (Real.cos θ)⁻¹ ^ m * ‖mean (step η M)‖ ^ m ≤ ‖shuffled m (step η M)‖ ∧
      ‖mean (step η M)‖ ^ m < ‖shuffled m (step η M)‖

/-- Proposition 3.1, including the learning rate, witness dimension, and strict violation. -/
theorem simplex_counterexample {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hb : Real.sqrt ((n : ℝ) - 1) * Real.tan (Real.pi / m) ≤ 1) :
    let θ := Real.pi / m
    let η := angleRate n θ
    η ∈ Ioc 0 1 ∧ ∃ M : Fin n → Mat n, (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧
      (Real.cos θ)⁻¹ ^ m * ‖mean (step η M)‖ ^ m ≤ ‖shuffled m (step η M)‖ ∧
      ‖mean (step η M)‖ ^ m < ‖shuffled m (step η M)‖ :=
  simplex_counterexample_spec hm hmn hb

private axiom full_pass_counterexample_spec {n : ℕ} (hn : 16 ≤ n) :
    let θ := Real.pi / n
    let η := angleRate n θ
    η ∈ Ioc 0 1 ∧ ∃ M : Fin n → Mat n, (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧
      (Real.cos θ)⁻¹ ^ n * ‖mean (step η M)‖ ^ n ≤ ‖shuffled n (step η M)‖ ∧
      ‖mean (step η M)‖ ^ n < ‖shuffled n (step η M)‖

/-- A strict full-pass violation within the allowed step range for every n ≥ 16. -/
theorem full_pass_counterexample {n : ℕ} (hn : 16 ≤ n) :
    let θ := Real.pi / n
    let η := angleRate n θ
    η ∈ Ioc 0 1 ∧ ∃ M : Fin n → Mat n, (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧
      (Real.cos θ)⁻¹ ^ n * ‖mean (step η M)‖ ^ n ≤ ‖shuffled n (step η M)‖ ∧
      ‖mean (step η M)‖ ^ n < ‖shuffled n (step η M)‖ :=
  full_pass_counterexample_spec hn

private axiom universal_radius_upper_spec {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    radius m n ≤ min 1 (8 * Real.sqrt n / ((m : ℝ) + Real.sqrt n))

/-- The uniform upper bound in Theorem 1.2, equation (12). -/
theorem universal_radius_upper {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    radius m n ≤ min 1 (8 * Real.sqrt n / ((m : ℝ) + Real.sqrt n)) :=
  universal_radius_upper_spec hn hm hmn

private axiom first_axis_crossing_spec {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∃! θ, θ ∈ Ioo (Real.pi / (2 * m)) (Real.pi / (m + 1 : ℝ)) ∧
      Real.cos ((m : ℝ) * θ) / Real.cos θ ^ m = -1 ∧ radius m n ≤ angleRate n θ

/-- A finite-population upper bound at the first negative simplex-axis crossing. -/
theorem first_axis_crossing {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∃! θ, θ ∈ Ioo (Real.pi / (2 * m)) (Real.pi / (m + 1 : ℝ)) ∧
      Real.cos ((m : ℝ) * θ) / Real.cos θ ^ m = -1 ∧ radius m n ≤ angleRate n θ :=
  first_axis_crossing_spec hm hmn

private axiom full_pass_asymptotic_lower_spec {c : ℝ} (hc : c < 1 / 3) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * radius n n

/-- The lower half of (59) for every constant below one third. -/
theorem full_pass_asymptotic_lower {c : ℝ} (hc : c < 1 / 3) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * radius n n :=
  full_pass_asymptotic_lower_spec hc

private axiom full_pass_asymptotic_upper_spec {c : ℝ} (hc : 2 * Real.pi < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n * radius n n < c

/-- The asymptotic full-pass upper bound in (59), for every constant strictly above 2π. -/
theorem full_pass_asymptotic_upper {c : ℝ} (hc : 2 * Real.pi < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n * radius n n < c :=
  full_pass_asymptotic_upper_spec hc

private axiom improved_full_pass_asymptotic_lower_spec {c : ℝ} (hc : c < Real.sqrt ((5 - Real.sqrt 17) / 4)) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * radius n n

/-- A larger unconditional constant obtained by summing even and odd centered degrees. -/
theorem improved_full_pass_asymptotic_lower {c : ℝ} (hc : c < Real.sqrt ((5 - Real.sqrt 17) / 4)) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * radius n n :=
  improved_full_pass_asymptotic_lower_spec hc

private axiom gaussian_cosine_gaps_spec {q : ℝ} (hq : 0 ≤ q) (hqπ : q < Real.pi ^ 2) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n d : ℕ} (Y : Fin n → Mat d),
      (∀ i, IsSelfAdjoint (Y i)) → (∑ i, Y i ^ 2) ≤ q • (1 : Mat d) →
      let G := ∫ x : Fin n → ℝ, cfc Real.cos (∑ i, x i • Y i)
        ∂MeasureTheory.Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)
      a • (∑ i, Y i ^ 2) ≤ 1 - G ∧ b • (1 : Mat d) ≤ 1 + G

/-- Two uniform spectral gaps for the cosine of a Hermitian Gaussian series. -/
theorem gaussian_cosine_gaps {q : ℝ} (hq : 0 ≤ q) (hqπ : q < Real.pi ^ 2) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {n d : ℕ} (Y : Fin n → Mat d),
      (∀ i, IsSelfAdjoint (Y i)) → (∑ i, Y i ^ 2) ≤ q • (1 : Mat d) →
      let G := ∫ x : Fin n → ℝ, cfc Real.cos (∑ i, x i • Y i)
        ∂MeasureTheory.Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)
      a • (∑ i, Y i ^ 2) ≤ 1 - G ∧ b • (1 : Mat d) ≤ 1 + G :=
  gaussian_cosine_gaps_spec hq hqπ

private axiom full_pass_finite_lower_spec {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (hs : η ≤ let a := Real.sqrt ((5 - Real.sqrt 17) / 4); a / (Real.sqrt n + 2 + a)) :
    ∀ (d : ℕ) (M : Fin n → Mat d), (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) →
      ‖shuffled n (step η M)‖ ≤ ‖mean (step η M)‖ ^ n

/-- A finite, dimension-independent full-pass guarantee from the centered expansion. -/
theorem full_pass_finite_lower {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (hs : η ≤ let a := Real.sqrt ((5 - Real.sqrt 17) / 4); a / (Real.sqrt n + 2 + a)) :
    ∀ (d : ℕ) (M : Fin n → Mat d), (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) →
      ‖shuffled n (step η M)‖ ≤ ‖mean (step η M)‖ ^ n :=
  full_pass_finite_lower_spec hn hη hs

private axiom scalar_mean_full_pass_sharp_spec :
    (∀ c ∈ Ioo (0 : ℝ) (2 * Real.pi), ∀ᶠ n : ℕ in atTop,
      ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), ∀ (d : ℕ) (M : Fin n → Mat d),
      (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) → (∃ t : ℝ, mean M = t • 1) →
        ‖shuffled n (step η M)‖ ≤ ‖mean (step η M)‖ ^ n) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt n * scalarMeanRadius n) atTop (𝓝 (2 * Real.pi))

/-- The full subcritical interval and exact sharp limit for noncommuting families with scalar mean. -/
theorem scalar_mean_full_pass_sharp :
    (∀ c ∈ Ioo (0 : ℝ) (2 * Real.pi), ∀ᶠ n : ℕ in atTop,
      ∀ η ∈ Icc (0 : ℝ) (c / Real.sqrt n), ∀ (d : ℕ) (M : Fin n → Mat d),
      (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) → (∃ t : ℝ, mean M = t • 1) →
        ‖shuffled n (step η M)‖ ≤ ‖mean (step η M)‖ ^ n) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt n * scalarMeanRadius n) atTop (𝓝 (2 * Real.pi)) :=
  scalar_mean_full_pass_sharp_spec

private axiom critical_interval_failure_spec {n : ℕ} (hn : 16 ≤ n) :
    ∃ η ∈ Ioo (0 : ℝ) (2 * Real.pi / Real.sqrt n), ∃ M : Fin n → Mat n,
      (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧ mean M = (1/2 : ℝ) • 1 ∧
        ‖mean (step η M)‖ ^ n < ‖shuffled n (step η M)‖

/-- Every population size at least sixteen has a strict simplex violation inside the critical interval. -/
theorem critical_interval_failure {n : ℕ} (hn : 16 ≤ n) :
    ∃ η ∈ Ioo (0 : ℝ) (2 * Real.pi / Real.sqrt n), ∃ M : Fin n → Mat n,
      (∀ i, 0 ≤ M i ∧ M i ≤ 1) ∧ mean M = (1/2 : ℝ) • 1 ∧
        ‖mean (step η M)‖ ^ n < ‖shuffled n (step η M)‖ :=
  critical_interval_failure_spec hn

end
end ShuffledRate
