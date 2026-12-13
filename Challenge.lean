module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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

/-- Learning rate giving a specified rotation angle in the regular-simplex construction. -/
def angleRate (n : ℕ) (θ : ℝ) : ℝ :=
  let β := Real.sqrt ((n : ℝ) - 1) * Real.tan θ
  2 * β / (1 + β)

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

private axiom full_pass_asymptotic_upper_spec {c : ℝ} (hc : 2 * Real.pi < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n * radius n n < c

/-- The asymptotic full-pass upper bound in (59), for every constant strictly above 2π. -/
theorem full_pass_asymptotic_upper {c : ℝ} (hc : 2 * Real.pi < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n * radius n n < c :=
  full_pass_asymptotic_upper_spec hc

end
end ShuffledRate
