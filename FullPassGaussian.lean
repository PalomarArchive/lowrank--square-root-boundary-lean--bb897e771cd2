module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic

/-! # Wick recursion for finite families of independent real Gaussian coordinates -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

abbrev standardGaussian := gaussianReal 0 1

/-- Product law of the Gaussian multipliers. -/
abbrev gaussianLaw (n : ℕ) := Measure.pi (fun _ : Fin n ↦ standardGaussian)

def gaussianMoment (k : ℕ) : ℝ := ∫ x : ℝ, x ^ k ∂standardGaussian

@[simp] theorem gaussianMoment_zero : gaussianMoment 0 = 1 := by simp [gaussianMoment]
@[simp] theorem gaussianMoment_one : gaussianMoment 1 = 0 := by simp [gaussianMoment]

/-- Integration by parts for scalar Gaussian moments, obtained by differentiating the mgf. -/
theorem gaussianMoment_succ_succ (k : ℕ) :
    gaussianMoment (k + 2) = (k + 1 : ℝ) * gaussianMoment k := by
  let f (x : ℝ) := Real.exp (x ^ 2 / 2)
  have hf : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have hm (r : ℕ) : iteratedDeriv r f 0 = gaussianMoment r := by
    have h := iteratedDeriv_mgf_zero (X := id) (μ := standardGaussian) (by simp) r
    simpa [mgf_id_gaussianReal, f, gaussianMoment] using h
  have hd : deriv f = id * f := by
    ext x
    have harg := ((hasDerivAt_id x).pow 2).div_const 2
    have h := harg.exp.deriv
    convert h using 1 <;> simp [f]
    ring
  rw [← hm, iteratedDeriv_succ', hd,
    iteratedDeriv_mul (contDiff_id.contDiffAt) ((hf.of_le (by simp)).contDiffAt)]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_id, hm]
  · intro i _ hi
    simp [iteratedDeriv_id, hi]
  · simp

def gaussianWord {n : ℕ} (l : List (Fin n)) (x : Fin n → ℝ) := (l.map x).prod

def wordMoment {n : ℕ} (l : List (Fin n)) := ∫ x, gaussianWord l x ∂gaussianLaw n

private theorem gaussianWord_eq_prod {n : ℕ} (l : List (Fin n)) (x : Fin n → ℝ) :
    gaussianWord l x = ∏ j, x j ^ l.count j := by
  induction l with
  | nil => simp [gaussianWord]
  | cons i l ih =>
    change x i * gaussianWord l x = _
    rw [ih]
    simp only [List.count_cons, pow_add, Finset.prod_mul_distrib]
    have h : (∏ j, x j ^ (if i == j then 1 else 0 : ℕ)) = x i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    rw [h, mul_comm]

theorem gaussianWord_integrable {n : ℕ} (l : List (Fin n)) :
    Integrable (gaussianWord l) (gaussianLaw n) := by
  simp_rw [funext (gaussianWord_eq_prod l)]
  apply Integrable.fintype_prod (f := fun i (t : ℝ) ↦ t ^ l.count i)
  intro i
  simpa only [id_eq] using integrable_pow_of_mem_interior_integrableExpSet
    (X := id) (μ := standardGaussian) (by simp) (l.count i)

/-- Independence factors a word into one scalar moment for each label. -/
theorem wordMoment_factorizes {n : ℕ} (l : List (Fin n)) :
    wordMoment l = ∏ i, gaussianMoment (l.count i) := by
  simp only [wordMoment, gaussianWord_eq_prod, gaussianMoment, gaussianLaw]
  exact integral_fintype_prod_eq_prod (fun i (t : ℝ) ↦ t ^ l.count i)

@[simp] theorem wordMoment_nil {n : ℕ} : wordMoment ([] : List (Fin n)) = 1 := by
  simp [wordMoment_factorizes]

/-- Pair the first coordinate with any one of the remaining copies of its label.
Each choice has the same moment after removing that coordinate. -/
theorem wick_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    wordMoment (i :: l) = (l.count i : ℝ) * wordMoment (l.erase i) := by
  classical
  rw [wordMoment_factorizes, wordMoment_factorizes,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ gaussianMoment ((l.erase i).count j)) (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i, gaussianMoment ((i :: l).count j)) =
      ∏ j ∈ Finset.univ.erase i, gaussianMoment ((l.erase i).count j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [hji, Ne.symm hji]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [List.count_cons_self, List.count_erase, beq_self_eq_true, ↓reduceIte]
  cases h : l.count i with
  | zero => simp
  | succ k => simp [gaussianMoment_succ_succ]

theorem wick_two {n : ℕ} (i j : Fin n) :
    wordMoment [i, j] = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [wick_cons, h, Ne.symm]

theorem wick_four {n : ℕ} (i j k l : Fin n) :
    wordMoment [i, j, k, l] = (if i = j ∧ k = l then 1 else 0) +
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  classical
  rw [wick_cons]
  rcases eq_or_ne i j with rfl | hij <;>
    rcases eq_or_ne i k with rfl | hik <;>
    rcases eq_or_ne i l with rfl | hil <;>
    simp_all [wick_two, Ne.symm]
  norm_num

end
end SquareRootBoundary.FullPass
