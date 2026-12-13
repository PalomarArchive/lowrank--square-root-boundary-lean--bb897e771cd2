module

public import QuadraticEnergy
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Quadratic forms and the two endpoint factors of an ordered product -/

@[expose] public section
namespace SquareRootBoundary.Energy
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Matrix
noncomputable section
abbrev Vec (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev op {d : ℕ} := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)

/-- Complex quadratic form at a fixed vector, linear in the matrix. -/
def rayleigh {d : ℕ} (v : Vec d) : Mat d →ₗ[ℝ] ℂ :=
  LinearMap.restrictScalars ℝ
    ({ toFun := fun A ↦ inner ℂ v (op A v)
       map_add' := by intro A C; simp [inner_add_right]
       map_smul' := by intro c A; simp [inner_smul_right] } : Mat d →ₗ[ℂ] ℂ)

theorem ray_nonneg {d : ℕ} {A : Mat d} (ha : 0 ≤ A) (v : Vec d) :
    0 ≤ (rayleigh v A).re := by
  have hop : 0 ≤ op A := by
    obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [map_mul, map_star]; exact star_mul_self_nonneg _
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hop).re_inner_nonneg_right v

theorem ray_mono {d : ℕ} {A C : Mat d} (h : A ≤ C) (v : Vec d) :
    (rayleigh v A).re ≤ (rayleigh v C).re := by
  have hh := ray_nonneg (sub_nonneg.mpr h) v
  simpa only [map_sub, Complex.sub_re, sub_nonneg] using hh

/-- For a Hermitian matrix nonnegativity can be tested on real parts of its quadratic forms. -/
theorem nonneg_of_ray {d : ℕ} {A : Mat d} (ha : IsSelfAdjoint A)
    (h : ∀ v, 0 ≤ (rayleigh v A).re) : 0 ≤ A := by
  have hop : IsSelfAdjoint (op A) := ha.map op
  have hp : (op A).IsPositive := by
    apply (ContinuousLinearMap.isPositive_iff' _).mpr
    refine ⟨hop, fun v ↦ ?_⟩
    have heq := ContinuousLinearMap.adjoint_inner_left (op A) v v
    change inner ℂ (star (op A) v) v = _ at heq
    rw [hop.star_eq] at heq
    have hconj := inner_conj_symm (𝕜 := ℂ) v (op A v)
    rw [heq] at hconj
    have him := congrArg Complex.im hconj
    change -(inner ℂ v (op A v)).im = _ at him
    rw [heq]
    apply Complex.nonneg_iff.mpr
    exact ⟨h v, by linarith⟩
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨ha, fun x ↦ ?_⟩
  have hh := hp.inner_nonneg_right (WithLp.toLp 2 x)
  simpa only [op, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp,
    dotProduct_comm (A *ᵥ x)] using hh

/-- The Rayleigh quotient of a positive Gram matrix is its squared action norm. -/
theorem square_action {d : ℕ} (A : Mat d) (v : Vec d) :
    ‖op A v‖ ^ 2 = (rayleigh v (star A * A)).re := by
  change ‖op A v‖ ^ 2 = (inner ℂ v (op (star A * A) v)).re
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

/-- Cauchy–Schwarz with the two endpoint vectors kept explicit. -/
theorem two_endpoints {d : ℕ} (P Y Q : Mat d) (v : Vec d) {c : ℝ} (hY : ‖Y‖ ≤ c) :
    ‖rayleigh v (star P * Y * Q)‖ ≤
      c * (‖op P v‖ ^ 2 + ‖op Q v‖ ^ 2) / 2 := by
  change ‖inner ℂ v (op (star P * Y * Q) v)‖ ≤ _
  simp only [map_mul, map_star, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hop := (op Y).le_opNorm (op Q v)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hop
  have hc := (norm_nonneg Y).trans hY
  calc
    _ ≤ ‖op P v‖ * ‖op Y (op Q v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖op P v‖ * (c * ‖op Q v‖) :=
      mul_le_mul_of_nonneg_left (hop.trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))) (norm_nonneg _)
    _ ≤ _ := by nlinarith [mul_nonneg hc (sq_nonneg (‖op P v‖ - ‖op Q v‖))]

/-- A squared endpoint norm is bounded by precisely the summand used in (25). -/
theorem endpoint_energy {d : ℕ} {B X : Mat d} (h0 : 0 ≤ B) (h1 : B ≤ 1) (hx : IsSelfAdjoint X)
    (a b : ℕ) (v : Vec d) :
    ‖op (B ^ b * X * B ^ a) v‖ ^ 2 ≤
    (rayleigh v (B ^ a * middle B X b * B ^ a)).re := by
  let P := B ^ b * X * B ^ a
  have hsa := IsSelfAdjoint.of_nonneg h0
  have hpow : B ^ (b+b) ≤ B ^ b := CStarAlgebra.pow_antitone h1 h0 (by omega)
  have hc := IsSelfAdjoint.conjugate_le_conjugate
    (IsSelfAdjoint.conjugate_le_conjugate hpow hx) (hsa.pow a)
  have heq : star P * P = B ^ a * (X * B ^ (b+b) * X) * B ^ a := by
    simp only [P, star_mul, (hsa.pow a).star_eq, (hsa.pow b).star_eq, hx.star_eq, pow_add, mul_assoc]
  have hh := ray_mono hc v
  change (rayleigh v (B ^ a * (X * B ^ (b+b) * X) * B ^ a)).re ≤ _ at hh
  rw [← heq] at hh
  apply le_trans _ hh
  change ‖op P v‖ ^ 2 ≤ (inner ℂ v (op (star P * P) v)).re
  rw [map_mul op (star P) P, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

end
end SquareRootBoundary.Energy
