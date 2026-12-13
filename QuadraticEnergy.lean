module

public import CenteredComparison
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # The quadratic energy in the finite sampling expansion

The normalization and the three gaps agree with equations (23)–(26) of the manuscript.
The argument uses the Loewner order throughout, including on the kernel of the mean.
-/

@[expose] public section
namespace SquareRootBoundary.Energy
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- Sum over all triples of gaps with total `m-2` and all component indices. -/
def gapSum {n d : ℕ} (m : ℕ) (f : ℕ → ℕ → ℕ → Fin n → Mat d) : Mat d :=
  ((n : ℝ) * (n - 1 : ℝ))⁻¹ • ∑ t ∈ Finset.range (m - 1),
    ∑ p ∈ Finset.antidiagonal t, ∑ i, f p.1 (m - 2 - t) p.2 i

private theorem gapSum_swap {n d : ℕ} (m : ℕ) (f : ℕ → ℕ → ℕ → Fin n → Mat d) :
    gapSum m (fun a b c i ↦ f c b a i) = gapSum m f := by
  unfold gapSum
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ ∑ i, f p.1 (m - 2 - t) p.2 i)

private theorem gapSum_add {n d : ℕ} (m : ℕ) (f g : ℕ → ℕ → ℕ → Fin n → Mat d) :
    gapSum m (fun a b c i ↦ f a b c i + g a b c i) = gapSum m f + gapSum m g := by
  simp only [gapSum, Finset.sum_add_distrib, smul_add]

private theorem gapSum_sub {n d : ℕ} (m : ℕ) (f g : ℕ → ℕ → ℕ → Fin n → Mat d) :
    gapSum m (fun a b c i ↦ f a b c i - g a b c i) = gapSum m f - gapSum m g := by
  simp only [gapSum, Finset.sum_sub_distrib, smul_sub]

private theorem gapSum_mono {n d m : ℕ} (hn : 2 ≤ n)
    {f g : ℕ → ℕ → ℕ → Fin n → Mat d}
    (h : ∀ a b c i, a + b + c + 2 = m → f a b c i ≤ g a b c i) :
    gapSum m f ≤ gapSum m g := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply smul_le_smul_of_nonneg_left _ (inv_nonneg.mpr (mul_nonneg (by positivity) (by linarith)))
  apply Finset.sum_le_sum
  intro t ht
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro i _
  apply h
  have ht' := Finset.mem_range.mp ht
  have hp' := Finset.mem_antidiagonal.mp hp
  omega

private theorem triangular_count (q : ℕ) :
    (∑ t ∈ Finset.range q, ((t : ℝ) + 1)) = (q : ℝ) * (q + 1 : ℝ) / 2 := by
  induction q with
  | zero => norm_num
  | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem gapSum_const {n d m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (T : Mat d) :
    gapSum m (fun _ _ _ (_ : Fin n) ↦ T) =
      ((m : ℝ) * (m - 1 : ℝ) / (2 * (n - 1 : ℝ))) • T := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  simp only [gapSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.Nat.card_antidiagonal, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,
    Nat.cast_one, smul_smul, ← Finset.sum_smul, ← Finset.sum_mul, triangular_count,
    Nat.cast_sub (show 1 ≤ m by omega)]
  congr 1
  field_simp
  ring

private theorem power_le_one {d : ℕ} {B : Mat d} (hb : 0 ≤ B) (hb' : B ≤ 1) (a : ℕ) :
    B ^ a ≤ 1 := by simpa using CStarAlgebra.pow_antitone hb' hb (Nat.zero_le a)

private theorem square_le_self {d : ℕ} {B : Mat d} (hb : 0 ≤ B) (hb' : B ≤ 1) :
    B ^ 2 ≤ B := by
  simpa only [pow_one] using CStarAlgebra.pow_antitone hb' hb (show 1 ≤ 2 by decide)

/-- Equation (28), the endpoint power difference is controlled by the full contraction deficit. -/
theorem power_difference_sq {d : ℕ} {B : Mat d} (hb : 0 ≤ B) (hb' : B ≤ 1)
    {a c m : ℕ} (ha : a ≤ m) (hc : c ≤ m) : (B ^ a - B ^ c) ^ 2 ≤ 1 - B ^ m := by
  have ordered (i j : ℕ) (hij : i ≤ j) (hjm : j ≤ m) :
      (B ^ i - B ^ j) ^ 2 ≤ 1 - B ^ m := by
    have h0 := sub_nonneg.mpr (CStarAlgebra.pow_antitone hb' hb hij)
    have hD := sub_le_sub (power_le_one hb hb' i) (CStarAlgebra.pow_antitone hb' hb hjm)
    exact (square_le_self h0 (hD.trans (sub_le_self _ (CStarAlgebra.pow_nonneg B m hb)))).trans hD
  rcases le_total a c with h | h
  · exact ordered a c h hc
  · simpa only [← neg_sub (B ^ c) (B ^ a), neg_sq] using ordered c a h ha

/-- The positive matrix in the middle of a quadratic word. -/
def middle {d : ℕ} (B X : Mat d) (b : ℕ) := X * B ^ b * X

private theorem middle_bounds {d : ℕ} {B X : Mat d} {δ : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hx : IsSelfAdjoint X) (hδ : ‖X‖ ≤ δ) (b : ℕ) :
    0 ≤ middle B X b ∧ middle B X b ≤ δ ^ 2 • (1 : Mat d) := by
  refine ⟨(IsSelfAdjoint.conjugate_nonneg (CStarAlgebra.pow_nonneg B b hb) hx), ?_⟩
  calc
    middle B X b ≤ X * 1 * X := IsSelfAdjoint.conjugate_le_conjugate (power_le_one hb hb' b) hx
    _ = X ^ 2 := by rw [mul_one, pow_two]
    _ ≤ ‖X ^ 2‖ • 1 := by
      simpa only [Algebra.algebraMap_eq_smul_one] using (hx.pow 2).le_algebraMap_norm_self
    _ ≤ δ ^ 2 • 1 := smul_le_smul_of_nonneg_right
      (by rw [CFC.norm_pow (𝕜 := ℝ) X 2 (by decide) hx]; exact pow_le_pow_left₀ (norm_nonneg X) hδ 2) zero_le_one

/-- The positive quadratic endpoint energy from (25). -/
def energy {n d : ℕ} (m : ℕ) (B : Mat d) (X : Fin n → Mat d) : Mat d :=
  gapSum m fun a b _ i ↦ B ^ a * middle B (X i) b * B ^ a

/-- The complete quadratic correction from (23). -/
def quadratic {n d : ℕ} (m : ℕ) (B : Mat d) (X : Fin n → Mat d) : Mat d :=
  gapSum m fun a b c i ↦ B ^ a * middle B (X i) b * B ^ c

private theorem gap_square {n d : ℕ} (m : ℕ) (B : Mat d) (X : Fin n → Mat d) :
    gapSum m (fun a b c i ↦ (B ^ a - B ^ c) * middle B (X i) b * (B ^ a - B ^ c)) =
    (energy m B X - quadratic m B X) + (energy m B X - quadratic m B X) := by
  let J := fun a b (_ : ℕ) i ↦ B ^ a * middle B (X i) b * B ^ a
  let K := fun a b c i ↦ B ^ a * middle B (X i) b * B ^ c
  have heq (a b c i) : (B ^ a - B ^ c) * middle B (X i) b * (B ^ a - B ^ c) =
      (J a b c i - K a b c i) + (J c b a i - K c b a i) := by
    dsimp [J, K]; noncomm_ring
  simp_rw [heq]
  rw [gapSum_add, gapSum_sub, gapSum_sub, gapSum_swap m J, gapSum_swap m K]
  rfl

private theorem gapSum_zero {n d : ℕ} (m : ℕ) :
    gapSum m (fun _ _ _ (_ : Fin n) ↦ (0 : Mat d)) = 0 := by simp [gapSum]

private theorem coefficient_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (δ : ℝ) :
    ((m : ℝ) * (m - 1 : ℝ) / (2 * (n - 1 : ℝ))) * δ ^ 2 ≤
      (m : ℝ) ^ 2 * δ ^ 2 / n / 2 := by
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn : (0 : ℝ) < n := by linarith
  have hn' : (0 : ℝ) < n - 1 := by linarith
  field_simp
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg δ)) (sub_nonneg.mpr hnr)]

/-- Lemma 2.2. The order bounds for the actual quadratic correction and endpoint
energy hold for arbitrary self-adjoint perturbations of a positive contraction. -/
theorem quadratic_energy_bounds {m n d : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {B : Mat d} {X : Fin n → Mat d} {δ : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hδ : ∀ i, ‖X i‖ ≤ δ) :
    let Θ := (m : ℝ) ^ 2 * δ ^ 2 / n
    let J := energy m B X
    let K := quadratic m B X
    0 ≤ J - K ∧ J - K ≤ (Θ / 4) • (1 - B ^ m) ∧
    0 ≤ J ∧ J ≤ (Θ / 2) • (1 : Mat d) := by
  dsimp only
  have hn : 2 ≤ n := by omega
  have hs (a : ℕ) := (IsSelfAdjoint.of_nonneg hb).pow a
  have hmid (i : Fin n) (b : ℕ) := middle_bounds hb hb' (hx i) (hδ i) b
  let D : Mat d := 1 - B ^ m
  have hD : 0 ≤ D := sub_nonneg.mpr (power_le_one hb hb' m)
  let E := fun (a b c : ℕ) (i : Fin n) ↦
    (B ^ a - B ^ c) * middle B (X i) b * (B ^ a - B ^ c)
  have hpos (a b c i) : 0 ≤ E a b c i :=
    IsSelfAdjoint.conjugate_nonneg (hmid i b).1 ((hs a).sub (hs c))
  have hupper (a b c i) (h : a + b + c + 2 = m) : E a b c i ≤ δ ^ 2 • D := by
    calc
      E a b c i ≤ (B ^ a - B ^ c) * (δ ^ 2 • 1) * (B ^ a - B ^ c) :=
        IsSelfAdjoint.conjugate_le_conjugate (hmid i b).2 ((hs a).sub (hs c))
      _ = δ ^ 2 • (B ^ a - B ^ c) ^ 2 := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_one, pow_two]
      _ ≤ _ := smul_le_smul_of_nonneg_left (power_difference_sq hb hb' (by omega) (by omega))
        (sq_nonneg δ)
  have h0 := gapSum_mono (m := m) hn (f := fun _ _ _ _ ↦ 0) (g := E) (fun a b c i _ ↦ hpos a b c i)
  have h1 := gapSum_mono (m := m) hn (g := fun _ _ _ _ ↦ δ ^ 2 • D) hupper
  change gapSum m E ≤ gapSum m (fun _ _ _ _ ↦ δ ^ 2 • D) at h1
  rw [gapSum_zero, show gapSum m E = _ from gap_square m B X] at h0
  rw [show gapSum m E = _ from gap_square m B X, gapSum_const hn hm, smul_smul] at h1
  let P := energy m B X - quadratic m B X
  change 0 ≤ P + P at h0
  change P + P ≤ _ at h1
  have hhalf (A : Mat d) : (1 / 2 : ℝ) • (A + A) = A := by
    rw [← two_smul ℝ A, smul_smul]; norm_num
  have hl := smul_nonneg (show (0 : ℝ) ≤ 1/2 by norm_num) h0
  rw [hhalf] at hl
  have hu := smul_le_smul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1/2 by norm_num)
  rw [hhalf, smul_smul] at hu
  have hc := coefficient_le hm hmn δ
  refine ⟨hl, hu.trans (smul_le_smul_of_nonneg_right (by linarith only [hc]) hD), ?_, ?_⟩
  · rw [← gapSum_zero (n := n) m]
    exact gapSum_mono hn fun a b c i _ ↦ IsSelfAdjoint.conjugate_nonneg (hmid i b).1 (hs a)
  · have hJ := gapSum_mono hn (m := m) (g := fun _ _ _ _ ↦ δ ^ 2 • (1 : Mat d))
          (f := fun a b _ i ↦ B ^ a * middle B (X i) b * B ^ a) (by
        intro a b c i _
        calc
          _ ≤ B ^ a * (δ ^ 2 • 1) * B ^ a :=
            IsSelfAdjoint.conjugate_le_conjugate (hmid i b).2 (hs a)
          _ = δ ^ 2 • B ^ (a + a) := by rw [mul_smul_comm, smul_mul_assoc, mul_one, pow_add]
          _ ≤ _ := smul_le_smul_of_nonneg_left (power_le_one hb hb' _) (sq_nonneg δ))
    rw [gapSum_const hn hm, smul_smul] at hJ
    exact hJ.trans (smul_le_smul_of_nonneg_right hc zero_le_one)

/-- Converting a relative remainder estimate to a norm comparison at any budget up to one. -/
theorem comparison_of_remainder_at_budget {m n d : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {B : Mat d} {X : Fin n → Mat d} {δ : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hδ : ∀ i, ‖X i‖ ≤ δ)
    {u : ℝ} (hu : u ≤ 1) (hΘ : (m : ℝ) ^ 2 * δ ^ 2 / n ≤ u)
    (hrem :
      let J := energy m B X
      let R := shuffled m (fun i ↦ B + X i) - B ^ m + quadratic m B X
      (-J ≤ R ∧ R ≤ J)) :
    let U := shuffled m (fun i ↦ B + X i)
    (-(u • (1 : Mat d)) ≤ U ∧ U ≤ 1 ∧ ‖U‖ ≤ 1) := by
  let U := shuffled m (fun i ↦ B + X i)
  let J := energy m B X
  let K := quadratic m B X
  let D := 1 - B ^ m
  let Θ := (m : ℝ) ^ 2 * δ ^ 2 / n
  have hD : 0 ≤ D := sub_nonneg.mpr (power_le_one hb hb' m)
  rcases quadratic_energy_bounds hm hmn hb hb' hx hδ with ⟨hk, hdiff, _, hj⟩
  change 0 ≤ J - K at hk
  change J - K ≤ (Θ / 4) • D at hdiff
  change J ≤ (Θ / 2) • 1 at hj
  change -J ≤ U - B ^ m + K ∧ U - B ^ m + K ≤ J at hrem
  have hK : K ≤ J := sub_nonneg.mp hk
  have hupper : U ≤ 1 := calc
    U = (U - B ^ m + K) + (B ^ m - K) := by abel
    _ ≤ J + (B ^ m - K) := add_le_add_left hrem.2 _
    _ = (J - K) + B ^ m := by abel
    _ ≤ D + B ^ m := add_le_add_left (hdiff.trans (by
      simpa only [one_smul] using smul_le_smul_of_nonneg_right
        (show Θ / 4 ≤ 1 by dsimp [Θ]; linarith) hD)) _
    _ = 1 := sub_add_cancel _ _
  have htwo : J + J ≤ u • 1 := calc
    J + J ≤ (Θ / 2) • 1 + (Θ / 2) • 1 := add_le_add hj hj
    _ = Θ • 1 := by rw [← add_smul]; congr 1; ring
    _ ≤ _ := smul_le_smul_of_nonneg_right hΘ zero_le_one
  have hlower : -(u • (1 : Mat d)) ≤ U := calc
    _ ≤ -(J + J) := neg_le_neg htwo
    _ = -J + -J := by abel
    _ ≤ (U - B ^ m + K) + -K := add_le_add hrem.1 (neg_le_neg hK)
    _ = U - B ^ m := by abel
    _ ≤ U := sub_le_self _ (CStarAlgebra.pow_nonneg B m hb)
  have hsa : IsSelfAdjoint U := by
    have hh : IsSelfAdjoint (1 - U) := IsSelfAdjoint.of_nonneg (sub_nonneg.mpr hupper)
    simpa only [sub_sub_cancel] using (IsSelfAdjoint.one (R := Mat d)).sub hh
  refine ⟨hlower, hupper, norm_le_of_order hsa zero_le_one ?_ (by simpa using hupper)⟩
  exact (neg_le_neg (smul_le_smul_of_nonneg_right hu
    (zero_le_one : (0 : Mat d) ≤ 1))).trans hlower


/-- The relative remainder estimate is sufficient to finish the normalized comparison.
Here the remainder refers to the concrete shuffled mean and the quadratic correction (23). -/
theorem comparison_of_remainder {m n d : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {B : Mat d} {X : Fin n → Mat d} {δ : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hδ : ∀ i, ‖X i‖ ≤ δ)
    (hΘ : (m : ℝ) ^ 2 * δ ^ 2 / n ≤ 1 / 9)
    (hrem :
      let J := energy m B X
      let R := shuffled m (fun i ↦ B + X i) - B ^ m + quadratic m B X
      (-J ≤ R ∧ R ≤ J)) :
    let U := shuffled m (fun i ↦ B + X i)
    (-((1 / 9 : ℝ) • (1 : Mat d)) ≤ U ∧ U ≤ 1 ∧ ‖U‖ ≤ 1) :=
  comparison_of_remainder_at_budget hm hmn hb hb' hx hδ (by norm_num) hΘ hrem

end
end SquareRootBoundary.Energy
