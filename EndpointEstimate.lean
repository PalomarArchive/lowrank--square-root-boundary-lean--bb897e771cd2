module

public import WordFactors
public import RayleighBounds
public import CenteredWords

/-! # Relative endpoint estimate for a marked word -/

@[expose] public section
namespace SquareRootBoundary.Expansion
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open SquareRootBoundary.Energy
noncomputable section

def localEnergy {d : ℕ} (B X : Mat d) (s : List Bool) (v : Vec d) : ℝ :=
  (rayleigh v (B ^ leading s * middle B X (leading (afterFirst s)) * B ^ leading s)).re

theorem localEnergy_nonneg {d : ℕ} {B X : Mat d} (hb : 0 ≤ B) (hx : IsSelfAdjoint X)
    (s : List Bool) (v : Vec d) : 0 ≤ localEnergy B X s v :=
  ray_nonneg (IsSelfAdjoint.conjugate_nonneg
    (IsSelfAdjoint.conjugate_nonneg (CStarAlgebra.pow_nonneg B _ hb) hx)
    ((IsSelfAdjoint.of_nonneg hb).pow _)) v

theorem sequence_endpoints {d : ℕ} [Nonempty (Fin d)] {B : Mat d} {δ : ℝ}
    (hb : 0 ≤ B) (hb' : B ≤ 1) (hδ : 0 ≤ δ) (s : List Bool) (hk : 3 ≤ marks s)
    (f : ℕ → Mat d) (hf : ∀ i, IsSelfAdjoint (f i)) (hn : ∀ i, ‖f i‖ ≤ δ) (v : Vec d) :
    ‖rayleigh v (sequenceProduct B s f)‖ ≤ δ ^ (marks s - 2) *
      (localEnergy B (f 0) s v + localEnergy B (f (marks s - 1)) s.reverse v) / 2 := by
  obtain ⟨a,b,t,c,e,hs,⟨u,hu⟩,⟨w,hw⟩⟩ := split_endpoints s hk
  let Y := sequenceProduct B t (fun i ↦ f (i+1))
  let P := B ^ b * f 0 * B ^ a
  let Q := B ^ c * f (marks t + 1) * B ^ e
  have hs' : marks s = marks t + 2 := by
    rw [hs]
    simp only [marks_append, marks_zeros, show marks [true] = 1 by rfl]
    omega
  have hsa := IsSelfAdjoint.of_nonneg hb
  have oneMark (g : ℕ → Mat d) : sequenceProduct B [true] g = g 0 := by simp [sequenceProduct]
  have hprod : sequenceProduct B s f = star P * Y * Q := by
    rw [hs]
    simp only [sequence_append, sequence_quiet, oneMark, marks_append, marks_zeros,
      show marks [true] = 1 by rfl, zero_add, add_zero, P, Q, Y,
      star_mul, (hsa.pow a).star_eq, (hsa.pow b).star_eq, (hf 0).star_eq, mul_assoc]
    simp [add_comm]
  have hnormB : ‖B‖ ≤ 1 := by
    simpa using CStarAlgebra.norm_le_norm_of_le_of_nonneg hb' hb
  have hY : ‖Y‖ ≤ δ ^ marks t := sequence_norm hnormB hδ t _ (fun i ↦ hn (i+1))
  have hsL : leading s = a ∧ leading (afterFirst s) = b := by
    rw [hs,hu]
    simp [List.append_assoc, leading_prefix, afterFirst_prefix]
  have hsR : leading s.reverse = e ∧ leading (afterFirst s.reverse) = c := by
    rw [hs,hw]
    simp only [List.reverse_append, List.reverse_replicate, List.reverse_singleton]
    simp [leading_prefix, afterFirst_prefix]
  have hL : ‖op P v‖^2 ≤ localEnergy B (f 0) s v := by
    simpa only [localEnergy, hsL.1, hsL.2] using endpoint_energy hb hb' (hf 0) a b v
  have hR : ‖op Q v‖^2 ≤ localEnergy B (f (marks s - 1)) s.reverse v := by
    have hlast : marks s - 1 = marks t + 1 := by omega
    simpa only [Q, localEnergy, hsR.1, hsR.2, hlast] using
      endpoint_energy hb hb' (hf (marks t + 1)) e c v
  rw [hprod]
  apply (two_endpoints P Y Q v hY).trans
  rw [show marks s - 2 = marks t by omega]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hL hR) (pow_nonneg hδ _)) (by norm_num)

/-- The two endpoint energies control the marked contribution after all distinct labelings
are summed. Bounds on the middle increments enter to power `k-2`. -/
theorem mask_endpoint_bound {n d : ℕ} [Nonempty (Fin d)] (hn : 0 < n)
    {B : Mat d} {X : Fin n → Mat d} {δ : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hδ : 0 ≤ δ) (hx : ∀ i, IsSelfAdjoint (X i)) (hnorm : ∀ i, ‖X i‖ ≤ δ)
    (hcent : ∑ i, X i = 0) (s : List Bool) (hk : 3 ≤ marks s) (v : Vec d) :
    let k := marks s
    ‖rayleigh v (maskMean B X s)‖ ≤
      ((n.descFactorial k : ℝ)⁻¹ * ((k-1).factorial : ℝ) * (n : ℝ) ^ (k/2-1) * δ ^ (k-2)) *
      ((∑ i, localEnergy B (X i) s v) + ∑ i, localEnergy B (X i) s.reverse v) / 2 := by
  classical
  let k := marks s
  let i₀ : Fin k := ⟨0, by dsimp [k]; omega⟩
  let i₁ : Fin k := ⟨k-1, by dsimp [k]; omega⟩
  let W := fun f : Fin k → Fin n ↦ rayleigh v (maskProduct B s (fun j ↦ X (f j)))
  let c := δ ^ (k-2)
  have hc : 0 ≤ c := pow_nonneg hδ _
  let L := fun i ↦ c * localEnergy B (X i) s v
  let R := fun i ↦ c * localEnergy B (X i) s.reverse v
  have hW (f : Fin k → Fin n) : ‖W f‖ ≤ (L (f i₀) + R (f i₁)) / 2 := by
    let g := extended (fun j ↦ X (f j))
    have hsa (j) : IsSelfAdjoint (g j) := by
      dsimp only [g,extended]; split_ifs; exact hx _; exact .zero _
    have hle (j) : ‖g j‖ ≤ δ := by
      dsimp only [g,extended]; split_ifs; exact hnorm _; simpa using hδ
    have h := sequence_endpoints hb hb' hδ s hk g hsa hle v
    have hfirst : g 0 = X (f i₀) := by simp [g,extended,i₀,show 0 < k by dsimp [k]; omega]
    have hlast : g (marks s - 1) = X (f i₁) := by
      change g (k-1) = _; simp [g,extended,i₁,show k-1 < k by dsimp [k]; omega]
    rw [hfirst, hlast, ← product_eq_extended B s (fun j ↦ X (f j)), mul_add] at h
    exact h
  have hzero (j) (f : Fin k → Fin n) : ∑ a, W (Function.update f j a) = 0 := by
    dsimp only [W]; rw [← map_sum]
    rw [centered_position (fun f ↦ maskProduct B s (fun j ↦ X (f j))) j hcent
      (fun g ↦ isolate_mark B X s j g) f, map_zero]
  have h := centered_endpoint_sum (by dsimp [k]; omega : 2 ≤ k) hn W hzero i₀ i₁ L R
    (fun i ↦ mul_nonneg hc (localEnergy_nonneg hb (hx i) _ _))
    (fun i ↦ mul_nonneg hc (localEnergy_nonneg hb (hx i) _ _)) hW
  dsimp only [L,R] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at h
  dsimp only
  rw [maskMean, map_smul, map_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
  change ((n.descFactorial k : ℝ)⁻¹ * ‖∑ f : Fin k ↪ Fin n, W f‖) ≤ _
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  dsimp [c,k]; ring

end
end SquareRootBoundary.Expansion
