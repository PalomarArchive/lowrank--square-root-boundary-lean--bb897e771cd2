module

public import SamplingMeans
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # The regular-simplex obstruction for the universal learning rate -/

@[expose] public section
namespace SquareRootBoundary

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace Simplex

def axis (n : ℕ) : Fin n → ℂ := fun _ ↦ ((Real.sqrt n)⁻¹ : ℝ)

def centered {n : ℕ} (i : Fin n) : Fin n → ℂ :=
  fun j ↦ (if i = j then 1 else 0) - (n : ℂ)⁻¹

def vertex {n : ℕ} (i : Fin n) : Fin n → ℂ :=
  (Real.sqrt ((n : ℝ) / (n - 1 : ℝ)) : ℂ) • centered i

theorem axis_star (n : ℕ) : star (axis n) = axis n := by
  funext j
  simp [axis, Pi.star_apply]

theorem vertex_star {n : ℕ} (i : Fin n) : star (vertex i) = vertex i := by
  funext j
  simp [vertex, centered, Pi.star_apply, apply_ite, RCLike.star_def]

theorem axis_dot {n : ℕ} (hn : 0 < n) : axis n ⬝ᵥ axis n = 1 := by
  have hs : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, axis, ← Complex.ofReal_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, Complex.ofReal_inj]
  field_simp
  nlinarith [Real.sq_sqrt (n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem axis_vertex {n : ℕ} (hn : 0 < n) (i : Fin n) : axis n ⬝ᵥ vertex i = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [vertex, dotProduct_smul]
  simp [dotProduct, axis, centered, ← Finset.mul_sum, Finset.sum_sub_distrib, hn0]

theorem vertex_sum {n : ℕ} (hn : 0 < n) : ∑ i : Fin n, vertex i = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (∑ i : Fin n, vertex i) =
    (Real.sqrt ((n : ℝ) / (n - 1 : ℝ)) : ℂ) • ∑ i : Fin n, centered i by
      simp [vertex, Finset.smul_sum]]
  have h : ∑ i : Fin n, centered i = 0 := by
    funext j
    simp [centered, Finset.sum_apply, Finset.sum_sub_distrib, hn0]
  simp [h]

theorem vertex_dot {n : ℕ} (hn : 1 < n) (i j : Fin n) :
    vertex i ⬝ᵥ vertex j = if i = j then 1 else -((n : ℂ) - 1)⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hr : (1 : ℝ) < n := by exact_mod_cast hn
  have hs : (Real.sqrt ((n : ℝ) / (n - 1 : ℝ)) : ℂ) ^ 2 = (n : ℂ) / (n - 1) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (n : ℝ) / (n - 1 : ℝ) by positivity)
  have hc : centered i ⬝ᵥ centered j = (if i = j then 1 else 0) - (n : ℂ)⁻¹ := by
    simp only [dotProduct, centered, sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp [ite_mul, mul_ite, hn0]
  rw [vertex, vertex, smul_dotProduct, dotProduct_smul, hc]
  simp only [smul_eq_mul, ← mul_assoc, ← pow_two, hs]
  split_ifs <;> field_simp
  all_goals ring

/-- The self-adjoint operator interchanging the axis and one simplex vertex. -/
def swap {n : ℕ} (i : Fin n) : Mat n :=
  vecMulVec (axis n) (vertex i) + vecMulVec (vertex i) (axis n)

theorem swap_selfAdjoint {n : ℕ} (i : Fin n) : IsSelfAdjoint (swap i) := by
  change (swap i)ᴴ = swap i
  simp [swap, axis_star, vertex_star, add_comm]

theorem swap_sum {n : ℕ} (hn : 0 < n) : ∑ i : Fin n, swap i = 0 := by
  ext j k
  have h (a : Fin n) : ∑ i : Fin n, vertex i a = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun (vertex_sum hn) a
  simp [swap, Matrix.sum_apply, vecMulVec_apply, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h]

theorem swap_cube {n : ℕ} (hn : 1 < n) (i : Fin n) : swap i ^ 3 = swap i := by
  have ha := axis_dot (show 0 < n by omega)
  have hz := axis_vertex (show 0 < n by omega) i
  have hz' : vertex i ⬝ᵥ axis n = 0 := by rw [dotProduct_comm, hz]
  have hv : vertex i ⬝ᵥ vertex i = 1 := by simp [vertex_dot hn]
  simp [pow_succ, swap, add_mul, mul_add, vecMulVec_mul_vecMulVec, ha, hz, hz', hv, add_comm]

/-- Equation (46), in the original complex matrix space. -/
def hessian {n : ℕ} (i : Fin n) : Mat n := (1 / 2 : ℝ) • (1 - swap i)

theorem swap_norm_le {n : ℕ} (hn : 1 < n) (i : Fin n) : ‖swap i‖ ≤ 1 := by
  have hp : ‖swap i ^ 3‖ = ‖swap i‖ ^ 3 :=
    CFC.norm_pow (𝕜 := ℝ) (swap i) 3 (by decide) (swap_selfAdjoint i)
  rw [swap_cube hn i] at hp
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖swap i‖ * (‖swap i‖ + 1) by positivity)]

theorem hessian_admissible {n : ℕ} (hn : 1 < n) (i : Fin n) :
    0 ≤ hessian i ∧ hessian i ≤ 1 := by
  have hu := IsSelfAdjoint.le_algebraMap_norm_self _ (swap_selfAdjoint i)
  have hl := IsSelfAdjoint.neg_algebraMap_norm_le_self _ (swap_selfAdjoint i)
  have hle : algebraMap ℝ (Mat n) ‖swap i‖ ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa using smul_le_smul_of_nonneg_right (swap_norm_le hn i) (zero_le_one : (0 : Mat n) ≤ 1)
  have hlow := (neg_le_neg hle).trans hl
  have hhigh := hu.trans hle
  constructor
  · exact smul_nonneg (by norm_num) (sub_nonneg.mpr hhigh)
  · have h : (1 : Mat n) - swap i ≤ 1 + 1 := by
      rw [sub_eq_add_neg]
      exact add_le_add (le_refl _) (neg_le.mp hlow)
    calc hessian i ≤ (1 / 2 : ℝ) • ((1 : Mat n) + 1) := smul_le_smul_of_nonneg_left h (by norm_num)
         _ = 1 := by module

/-- `I + β Sᵢ` is the normalized update in equation (48). -/
def normalized {n : ℕ} (β : ℝ) (i : Fin n) : Mat n := 1 + β • swap i

def phase (t : ℝ) (k : ℕ) : ℂ := (1 + (t : ℂ) * Complex.I) ^ k

private theorem phase_step (t : ℝ) (k : ℕ) :
    (phase t (k + 1)).re = (phase t k).re - t * (phase t k).im ∧
    (phase t (k + 1)).im = (phase t k).im + t * (phase t k).re := by
  constructor <;> simp [phase, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

private theorem normalized_apply {n : ℕ} (β : ℝ) (i : Fin n) (x : Fin n → ℂ) :
    normalized β i *ᵥ x = x + (β : ℂ) •
      ((vertex i ⬝ᵥ x) • axis n + (axis n ⬝ᵥ x) • vertex i) := by
  simp [normalized, swap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

/-- Each fresh label has the same projection. The invariant is valid even on a full pass. -/
theorem word_projection {n : ℕ} (hn : 1 < n) (t : ℝ) (l : List (Fin n)) (hl : l.Nodup) :
    let s := Real.sqrt ((n : ℝ) - 1)
    let v := (l.map (normalized (s * t))).prod *ᵥ axis n
    axis n ⬝ᵥ v = ((phase t l.length).re : ℂ) ∧
      ∀ j ∉ l, vertex j ⬝ᵥ v = -((phase t l.length).im : ℂ) / s := by
  let s := Real.sqrt ((n : ℝ) - 1)
  have hnr : (1 : ℝ) < n := by exact_mod_cast hn
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by dsimp [s]; positivity)
  have hsq : (s : ℂ) ^ 2 = (n : ℂ) - 1 := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith)
  have hav := axis_vertex (show 0 < n by omega)
  have hva (j : Fin n) : vertex j ⬝ᵥ axis n = 0 := by rw [dotProduct_comm, hav]
  have haa := axis_dot (show 0 < n by omega)
  change axis n ⬝ᵥ ((l.map (normalized (s * t))).prod *ᵥ axis n) = ((phase t l.length).re : ℂ) ∧
      ∀ j ∉ l, vertex j ⬝ᵥ ((l.map (normalized (s * t))).prod *ᵥ axis n) =
        -((phase t l.length).im : ℂ) / (s : ℂ)
  induction l with
  | nil => simp [phase, haa, hva]
  | cons i l ih =>
    obtain ⟨hi, hnodup⟩ := List.nodup_cons.mp hl
    obtain ⟨ha, hz⟩ := ih hnodup
    change axis n ⬝ᵥ ((l.map (normalized (s * t))).prod *ᵥ axis n) = _ at ha
    change ∀ j ∉ l, vertex j ⬝ᵥ ((l.map (normalized (s * t))).prod *ᵥ axis n) = _ at hz
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, normalized_apply,
      dotProduct_add, dotProduct_smul, haa, hav, hva, ha, hz i hi, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, List.length_cons]
    obtain ⟨hpr, hpi⟩ := phase_step t l.length
    constructor
    · rw [hpr]
      push_cast
      field_simp [hs]
      ring
    · intro j hj
      have hji : j ≠ i := fun h ↦ hj (List.mem_cons.mpr (Or.inl h))
      have hjl : j ∉ l := fun h ↦ hj (List.mem_cons.mpr (Or.inr h))
      rw [hz j hjl, vertex_dot hn, hpi, ← hsq]
      simp only [hji, ite_false]
      push_cast
      field_simp [hs]
      ring

/-- The exact Rayleigh quotient of the actual uniform distinct-tuple average. -/
theorem shuffled_projection {n m : ℕ} (hn : 1 < n) (hmn : m ≤ n) (t : ℝ) :
    axis n ⬝ᵥ (shuffled m (normalized (Real.sqrt ((n : ℝ) - 1) * t)) *ᵥ axis n) =
      ((phase t m).re : ℂ) := by
  let L : Mat n →ₗ[ℝ] ℂ :=
    { toFun := fun A ↦ axis n ⬝ᵥ (A *ᵥ axis n)
      map_add' := by intros; simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := by intros; simp [Matrix.smul_mulVec, dotProduct_smul] }
  change L (shuffled m _) = _
  simp only [shuffled, map_smul, map_sum]
  have hw (f : Fin m ↪ Fin n) :
      L (word (normalized (Real.sqrt ((n : ℝ) - 1) * t)) (List.ofFn f)) = ((phase t m).re : ℂ) := by
    have hd := List.nodup_ofFn.mpr f.injective
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, word, List.length_reverse, List.length_ofFn]
      using (word_projection hn t (List.ofFn f).reverse (List.nodup_reverse.mpr hd)).1
  simp only [hw, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (tupleCard_pos hmn).ne', one_smul]

theorem norm_axis_projection_le {n : ℕ} (hn : 0 < n) (A : Mat n) :
    ‖axis n ⬝ᵥ (A *ᵥ axis n)‖ ≤ ‖A‖ := by
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (axis n)
  have huu : inner ℂ u u = 1 := by
    rw [EuclideanSpace.inner_toLp_toLp, axis_star, axis_dot hn]
  have hu : ‖u‖ = 1 := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
    rw [huu] at hh
    have hh' : (1 : ℝ) = ‖u‖ ^ 2 := by
      apply Complex.ofReal_injective
      push_cast
      exact hh
    nlinarith [norm_nonneg u]
  have h := norm_inner_le_norm (𝕜 := ℂ) u (Matrix.toEuclideanCLM (𝕜 := ℂ) A u)
  have hA := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm u
  rw [Matrix.l2_opNorm_toEuclideanCLM, hu, mul_one] at hA
  rw [hu, one_mul] at h
  refine le_trans ?_ hA
  simpa only [u, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, axis_star,
    dotProduct_comm (A *ᵥ axis n)] using h

/-- Step size corresponding to the normalized perturbation amplitude `β`. -/
def rate (β : ℝ) : ℝ := 2 * β / (1 + β)

theorem step_eq {n : ℕ} {β : ℝ} (hb : 0 ≤ β) :
    step (rate β) (hessian (n := n)) = fun i ↦ (1 + β)⁻¹ • normalized β i := by
  funext i
  have hd : 1 + β ≠ 0 := by positivity
  have h₁ : 1 - rate β * (1 / 2) = (1 + β)⁻¹ := by unfold rate; field_simp; ring
  have h₂ : rate β * (1 / 2) = (1 + β)⁻¹ * β := by unfold rate; field_simp
  calc
    _ = (1 - rate β * (1 / 2)) • (1 : Mat n) + (rate β * (1 / 2)) • swap i := by
      unfold step hessian
      module
    _ = _ := by rw [h₁, h₂]; unfold normalized; module

theorem mean_normalized {n : ℕ} (hn : 0 < n) (β : ℝ) :
    mean (normalized (n := n) β) = 1 := by
  have h := mean_const (d := n) hn 1
  simpa only [mean, normalized, Finset.sum_add_distrib, ← Finset.smul_sum, swap_sum hn,
    smul_zero, add_zero] using! h

/-- A quantitative lower bound on the spectral norm by the exact simplex-axis coefficient. -/
theorem norm_ratio_bound {m n : ℕ} (hn : 1 < n) (hmn : m ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    let β := Real.sqrt ((n : ℝ) - 1) * t
    let A := step (rate β) (hessian (n := n))
    |(phase t m).re| * ‖mean A‖ ^ m ≤ ‖shuffled m A‖ := by
  let β := Real.sqrt ((n : ℝ) - 1) * t
  have hb : 0 ≤ β := by dsimp [β]; positivity
  have hρ : 0 < (1 + β)⁻¹ := by positivity
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hu := norm_axis_projection_le (show 0 < n by omega) (shuffled m (normalized β))
  rw [show axis n ⬝ᵥ (shuffled m (normalized β) *ᵥ axis n) = _ from
    shuffled_projection hn hmn t, Complex.norm_real, Real.norm_eq_abs] at hu
  have hm : mean (step (rate β) (hessian (n := n))) = (1 + β)⁻¹ • (1 : Mat n) := by
    rw [step_eq hb]
    unfold mean
    rw [← Finset.smul_sum, smul_comm]
    exact congrArg ((1 + β)⁻¹ • ·) (mean_normalized (by omega) β)
  change |(phase t m).re| * ‖mean (step (rate β) hessian)‖ ^ m ≤
    ‖shuffled m (step (rate β) (hessian (n := n)))‖
  rw [hm, step_eq hb, shuffled_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hρ, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hρ.le m),
    mul_comm]
  exact mul_le_mul_of_nonneg_left hu (pow_nonneg hρ.le m)

/-- A strictly superunit coefficient yields a violation by the explicit Hessians. -/
theorem hessian_fails {m n : ℕ} (hn : 1 < n) (hmn : m ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (hp : 1 < |(phase t m).re|) :
    let A := step (rate (Real.sqrt ((n : ℝ) - 1) * t)) (hessian (n := n))
    ‖mean A‖ ^ m < ‖shuffled m A‖ := by
  let β := Real.sqrt ((n : ℝ) - 1) * t
  have hb : 0 ≤ β := by dsimp [β]; positivity
  have hl := norm_ratio_bound hn hmn t ht
  have hpos : 0 < ‖mean (step (rate β) (hessian (n := n)))‖ := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    rw [step_eq hb, mean, ← Finset.smul_sum, smul_comm]
    change 0 < ‖(1 + β)⁻¹ • mean (normalized (n := n) β)‖
    rw [mean_normalized (by omega), norm_smul, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (1 + β)⁻¹)]
    positivity
  have hh := (mul_lt_mul_of_pos_right hp (pow_pos hpos m))
  rw [one_mul] at hh
  exact hh.trans_le hl

theorem comparison_fails {m n : ℕ} (hn : 1 < n) (hmn : m ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (hp : 1 < |(phase t m).re|) :
    ¬ Comparison m n (rate (Real.sqrt ((n : ℝ) - 1) * t)) := by
  intro h
  exact (hessian_fails hn hmn ht hp).not_ge
    (h n hessian (fun i ↦ (hessian_admissible hn i).1) (fun i ↦ (hessian_admissible hn i).2))

/-- De Moivre's formula gives the scalar expression from (52), at every angle. -/
theorem phase_tan (m : ℕ) (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    (phase (Real.tan θ) m).re = Real.cos ((m : ℝ) * θ) / Real.cos θ ^ m := by
  have hco : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc
  have he : (1 + (Real.tan θ : ℂ) * Complex.I) =
      (Complex.cos θ + Complex.sin θ * Complex.I) / (Real.cos θ : ℂ) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    field_simp
  rw [phase, he, div_pow, Complex.cos_add_sin_mul_I_pow]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_pow]
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero]

/-- The bad learning rate obtained by setting the rotation angle to `θ`. -/
def angleRate (n : ℕ) (θ : ℝ) : ℝ := rate (Real.sqrt ((n : ℝ) - 1) * Real.tan θ)

theorem radius_le_of_angle {m n : ℕ} (hn : 1 < n) (hmn : m ≤ n) {θ : ℝ}
    (hθ : 0 < θ) (hut : θ < Real.pi / 2)
    (hbad : Real.cos ((m : ℝ) * θ) < -(Real.cos θ ^ m)) :
    radius m n ≤ angleRate n θ := by
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hut⟩
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hut
  apply radius_le_of_failure (by unfold angleRate rate; positivity)
  apply comparison_fails hn hmn ht.le
  rw [phase_tan m θ hc.ne']
  apply lt_of_lt_of_le _ (neg_le_abs _)
  rw [lt_neg, div_lt_iff₀ (pow_pos hc m)]
  linarith

private theorem angle_pos_lt {k : ℕ} (hk : 2 < k) :
    0 < Real.pi / k ∧ Real.pi / k < Real.pi / 2 := by
  have hk' : (2 : ℝ) < k := by exact_mod_cast hk
  exact ⟨by positivity, div_lt_div_of_pos_left Real.pi_pos (by norm_num) hk'⟩

/-- The simplex Hessians themselves give a strict violation at the half-turn. -/
theorem half_turn_witness {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    let θ := Real.pi / m
    let A := step (angleRate n θ) (hessian (n := n))
    (Real.cos θ)⁻¹ ^ m * ‖mean A‖ ^ m ≤ ‖shuffled m A‖ ∧ ‖mean A‖ ^ m < ‖shuffled m A‖ := by
  let θ := Real.pi / (m : ℝ)
  obtain ⟨hθ, hu⟩ := angle_pos_lt hm
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu⟩
  have hc1 : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
      (show θ ≤ Real.pi by dsimp [θ]; linarith [Real.pi_pos]) hθ
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmt : (m : ℝ) * θ = Real.pi := by dsimp [θ]; field_simp
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hu
  have he : (phase (Real.tan θ) m).re = -((Real.cos θ)⁻¹ ^ m) := by
    rw [phase_tan m θ hc.ne', hmt, Real.cos_pi, inv_pow]
    ring
  have hp : 1 < (Real.cos θ)⁻¹ ^ m := one_lt_pow₀ (one_lt_inv_iff₀.mpr ⟨hc, hc1⟩) (by omega)
  have ha : |(phase (Real.tan θ) m).re| = (Real.cos θ)⁻¹ ^ m := by
    rw [he, abs_neg, abs_of_pos (by positivity)]
  exact ⟨ha ▸ norm_ratio_bound (by omega) hmn (Real.tan θ) ht.le,
    hessian_fails (by omega) hmn ht.le (ha.symm ▸ hp)⟩

/-- Proposition 3.1 and its consequence for the universal radius. -/
theorem half_turn {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    let θ := Real.pi / m
    let A := step (angleRate n θ) (hessian (n := n))
    (Real.cos θ)⁻¹ ^ m * ‖mean A‖ ^ m ≤ ‖shuffled m A‖ ∧
      ¬ Comparison m n (angleRate n θ) ∧ radius m n ≤ angleRate n θ := by
  obtain ⟨hratio, hbad⟩ := half_turn_witness hm hmn
  have hf : ¬ Comparison m n (angleRate n (Real.pi / m)) := fun h ↦
    hbad.not_ge (h n hessian (fun i ↦ (hessian_admissible (by omega) i).1)
      (fun i ↦ (hessian_admissible (by omega) i).2))
  obtain ⟨hθ, hθu⟩ := angle_pos_lt (show 2 < m by omega)
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθu
  exact ⟨hratio, hf, radius_le_of_failure (by unfold angleRate rate; positivity) hf⟩

/-- A smaller explicit obstruction. At `θ = π/(m+1)` the axis coefficient is `-sec(θ)^(m-1)`. -/
theorem before_half_turn {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    radius m n ≤ angleRate n (Real.pi / ((m : ℝ) + 1)) := by
  let θ := Real.pi / ((m : ℝ) + 1)
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hu : θ < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu⟩
  have hc1 : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
      (show θ ≤ Real.pi by linarith [Real.pi_pos]) hθ
  have hmt : (m : ℝ) * θ = Real.pi - θ := by dsimp [θ]; field_simp; ring
  apply radius_le_of_angle (by omega) hmn hθ hu
  rw [hmt, Real.cos_pi_sub, neg_lt_neg_iff]
  simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ hc hc1 (show 1 < m by omega)

end Simplex
end
end SquareRootBoundary
