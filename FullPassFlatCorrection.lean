module

public import FullPassCoefficientError
public import QuadraticTerm

/-! # Relative finite-shuffle correction for zero total drift -/

@[expose] public section
namespace SquareRootBoundary.FullPass
open Energy Expansion Finset Filter
open scoped BigOperators Classical MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

private def tupleProd {k n d : ℕ} (X : Fin n → Mat d) (f : Fin k → Fin n) : Mat d :=
  (List.ofFn fun j ↦ X (f j)).prod

private theorem tuple_norm {k n d : ℕ} [Nonempty (Fin d)] {δ : ℝ} {X : Fin n → Mat d}
    (hδ : 0 ≤ δ) (hnorm : ∀ i, ‖X i‖ ≤ δ) (f : Fin k → Fin n) : ‖tupleProd X f‖ ≤ δ^k := by
  induction k with
  | zero => simp [tupleProd]
  | succ k ih =>
    change ‖(List.ofFn fun j ↦ X (f j)).prod‖ ≤ _
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact (norm_mul_le ..).trans (mul_le_mul (hnorm _) (ih (fun j ↦ f j.succ))
      (norm_nonneg _) hδ)

private theorem tuple_ends {m n d : ℕ} [Nonempty (Fin d)] {δ : ℝ} {X : Fin n → Mat d}
    (hδ : 0 ≤ δ) (hX : ∀ i, IsSelfAdjoint (X i)) (hnorm : ∀ i, ‖X i‖ ≤ δ)
    (f : Fin (m+2) → Fin n) (v : Vec d) :
    ‖rayleigh v (tupleProd X f)‖ ≤ δ^m *
      (‖op (X (f 0)) v‖^2 + ‖op (X (f (Fin.last (m+1)))) v‖^2) / 2 := by
  let u (j : Fin m) := f j.castSucc.succ
  have h := two_endpoints (X (f 0)) (tupleProd X u) (X (f (Fin.last (m+1)))) v
    (tuple_norm hδ hnorm u)
  rw [(hX _).star_eq] at h
  convert h using 3
  rw [tupleProd, List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.concat_eq_append,
    List.prod_append, List.prod_singleton, mul_assoc]
  rfl

private theorem ray_complex_smul {d : ℕ} (v : Vec d) (c : ℂ) (A : Mat d) :
    rayleigh v (c • A) = c * rayleigh v A := by
  change inner ℂ v (op (c • A) v) = _
  rw [map_smul, smul_apply, inner_smul_right]
  rfl

private def deltaCoeff {k n : ℕ} (f : Fin k → Fin n) : ℂ :=
  shuffleCoeff (occupancy f) - gaussianCoeff (occupancy f)

private theorem full_sub_gaussian {n d : ℕ} {X : Fin n → Mat d} (hx : ∑ i, X i = 0) (k : ℕ) :
    fullTerm X k - gaussianTerm X k = (k.factorial : ℝ)⁻¹ •
      ∑ f : Fin k → Fin n, deltaCoeff f • tupleProd X f := by
  rw [fullTerm_centered hx, gaussianTerm, ← smul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro f _
  rw [deltaCoeff, sub_smul, shuffleCoeff_word, Complex.coe_smul]
  rfl

private def degreeMass (n k : ℕ) (δ : ℝ) : ℝ :=
  (∑ f : Fin k → Fin n, collisionWeight (occupancy f) * δ^k) / k.factorial

private theorem degreeMass_nonneg (n k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ degreeMass n k δ :=
  div_nonneg (sum_nonneg fun f _ ↦ mul_nonneg (collisionWeight_nonneg _) (pow_nonneg hδ k))
    (by positivity)

private theorem scaled_word_sum {m n d : ℕ} [Nonempty (Fin d)] [NeZero n] {δ : ℝ}
    {X : Fin n → Mat d} (hδ : 0 ≤ δ) (hX : ∀ i, IsSelfAdjoint (X i)) (hnorm : ∀ i, ‖X i‖ ≤ δ)
    (v : Vec d) :
    (n : ℝ) * δ^2 * ‖rayleigh v (∑ f : Fin (m+2) → Fin n, deltaCoeff f • tupleProd X f)‖ ≤
      2 * (∑ f : Fin (m+2) → Fin n, collisionWeight (occupancy f) * δ^(m+2)) *
        ∑ i, ‖op (X i) v‖^2 := by
  let E (i : Fin n) := ‖op (X i) v‖^2
  let W (f : Fin (m+2) → Fin n) := collisionWeight (occupancy f)
  let s := (∑ f : Fin (m+2) → Fin n, W f) * ∑ i, E i
  have hmarg (p : Fin (m+2)) : (n : ℝ) * (∑ f, W f * E (f p)) = s :=
    endpoint_marginal p E W collisionWeight_relabel
  have hw (f : Fin (m+2) → Fin n) :
      ‖rayleigh v (deltaCoeff f • tupleProd X f)‖ ≤ δ^m *
        (W f * E (f 0) + W f * E (f (Fin.last (m+1)))) := by
    rw [ray_complex_smul, norm_mul]
    exact (mul_le_mul (coefficient_error_le _) (tuple_ends hδ hX hnorm f v) (norm_nonneg _)
      (mul_nonneg (by norm_num) (collisionWeight_nonneg _))).trans_eq (by dsimp only [W, E]; ring)
  have hr := (norm_sum_le Finset.univ (fun f : Fin (m+2) → Fin n ↦
    rayleigh v (deltaCoeff f • tupleProd X f))).trans (sum_le_sum (fun f _ ↦ hw f))
  rw [← map_sum, ← mul_sum, sum_add_distrib] at hr
  have hs : (n : ℝ) * δ^2 * (δ^m * ((∑ f, W f * E (f 0)) +
      ∑ f, W f * E (f (Fin.last (m+1))))) = 2 * δ^(m+2) * s := by
    rw [pow_add]
    linear_combination (δ^2 * δ^m) * (hmarg 0) + (δ^2 * δ^m) * (hmarg (Fin.last (m+1)))
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (n : ℝ) * δ^2)).trans_eq (hs.trans ?_)
  dsimp only [s, W, E]
  rw [← sum_mul]
  ring

private theorem degree_error {k n d : ℕ} [Nonempty (Fin d)] [NeZero n] {δ : ℝ}
    {X : Fin n → Mat d} (hx : ∑ i, X i = 0) (hδ : 0 ≤ δ) (hX : ∀ i, IsSelfAdjoint (X i))
    (hnorm : ∀ i, ‖X i‖ ≤ δ) (v : Vec d) :
    (n : ℝ) * δ^2 * ‖rayleigh v (fullTerm X k - gaussianTerm X k)‖ ≤
      2 * degreeMass n k δ * ∑ i, ‖op (X i) v‖^2 := by
  rw [full_sub_gaussian hx]
  by_cases hk : k < 2
  · have he (f : Fin k → Fin n) : deltaCoeff f = 0 := by
      have hb : ¬ longCollision (occupancy f) := by
        rintro ⟨_, i, hi⟩
        have h := (occupancy_count f i).le.trans List.count_le_length
        rw [List.length_ofFn] at h
        omega
      have hh := coefficient_error_le (occupancy f)
      rw [collisionWeight, ite_eq_right hb, mul_zero, norm_le_zero_iff] at hh
      exact hh
    simp only [he, zero_smul, sum_const_zero, smul_zero, map_zero, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (degreeMass_nonneg _ _ hδ)) (sum_nonneg (fun i _ ↦ sq_nonneg _))
  · obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
    have h := scaled_word_sum (m := m) hδ hX hnorm v
    let r := (((m+2).factorial : ℝ))⁻¹
    have hr : 0 ≤ r := by dsimp [r]; positivity
    rw [map_smul, norm_smul, Real.norm_of_nonneg hr]
    calc
      _ = r * ((n : ℝ) * δ^2 * _) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hr
      _ = _ := by dsimp [degreeMass, r]; ring

private theorem partial_mass_bound {n : ℕ} {δ C : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/2)
    (hn : n * δ^2 ≤ C) (N : ℕ) :
    (∑ k ∈ range (N+1), degreeMass n k δ) ≤ n * (2 * δ^3) * Real.exp (2*C) := by
  simpa only [degreeMass, collisionWeight, ite_mul, mul_ite, mul_zero, zero_mul] using
    long_collision_mass hδ hs hn N

/-- For centered increments the finite-shuffle correction has a relative error
of at most 4 exp(2C) δ in the covariance quadratic form, uniformly in dimension. -/
theorem zero_drift_finite_correction {n d : ℕ} [Nonempty (Fin d)] (hn : 0 < n)
    {δ C : ℝ} {X : Fin n → Mat d} (hc : ∑ i, X i = 0)
    (hX : ∀ i, IsSelfAdjoint (X i)) (hδ : 0 < δ) (hs : δ ≤ 1/2) (hC : n * δ^2 ≤ C)
    (hnorm : ∀ i, ‖X i‖ ≤ δ) :
    let D := shuffled n (fun i ↦ 1 + X i) - dampedGaussian 0 X
    let Q := ∑ i, X i ^ 2
    let e := 4 * Real.exp (2*C) * δ
    (-(e • Q) ≤ D ∧ D ≤ e • Q) := by
  intro D Q e
  let : NeZero n := ⟨hn.ne'⟩
  have hF := shuffled_selfAdjoint (m := n) _ (fun i ↦ (IsSelfAdjoint.one (Mat d)).add (hX i))
  have hD : IsSelfAdjoint D := hF.sub (dampedGaussian_selfAdjoint (.zero _) hX)
  have hQ : IsSelfAdjoint Q := .of_nonneg (sum_nonneg (fun i _ ↦ (hX i).sq_nonneg))
  have hsa : IsSelfAdjoint (e • Q) := IsSelfAdjoint.smul (IsSelfAdjoint.all e) hQ
  have hfull : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ range (N+1), fullTerm X k) = shuffled n (fun i ↦ 1 + X i) := by
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [full_expansion]
    apply (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) _).symm
    intro k _ hk
    exact fullTerm_eq_zero _ (by simp only [mem_range, not_lt] at hk; omega)
  have htF : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N+1), fullTerm X k) atTop
      (𝓝 (shuffled n (fun i ↦ 1 + X i))) :=
    tendsto_const_nhds.congr' (hfull.mono fun _ h ↦ h.symm)
  have htG := (gaussianTerm_tendsto X).comp (tendsto_add_atTop_nat 1)
  let R (N : ℕ) := ∑ k ∈ range (N+1), (fullTerm X k - gaussianTerm X k)
  have ht : Tendsto R atTop (𝓝 D) := by
    simpa only [R, D, sum_sub_distrib, Function.comp_def] using htF.sub htG
  have hbound (v : Vec d) : |(rayleigh v D).re| ≤ e * (rayleigh v Q).re := by
    let E := ∑ i, ‖op (X i) v‖^2
    have he : 0 ≤ E := sum_nonneg (fun i _ ↦ sq_nonneg _)
    have heq : E = (rayleigh v Q).re := by
      dsimp only [E, Q]
      rw [map_sum, Complex.re_sum]
      apply sum_congr rfl
      intro i _
      simpa only [(hX i).star_eq, pow_two] using square_action (X i) v
    have hN (N : ℕ) : (n : ℝ) * δ^2 * ‖rayleigh v (R N)‖ ≤
        2 * ((n : ℝ) * (2 * δ^3) * Real.exp (2*C)) * E := calc
      _ ≤ (n : ℝ) * δ^2 * ∑ k ∈ range (N+1), ‖rayleigh v (fullTerm X k - gaussianTerm X k)‖ := by
        dsimp only [R]
        rw [map_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ k ∈ range (N+1), 2 * degreeMass n k δ * E := by
        rw [Finset.mul_sum]
        exact sum_le_sum fun k _ ↦ degree_error hc hδ.le hX hnorm v
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (partial_mass_bound hδ.le hs hC _) (by norm_num)) he
    have hlim := le_of_tendsto ((tendsto_const_nhds (x := (n : ℝ)*δ^2)).mul
      (((rayleigh v).toContinuousLinearMap.continuous.tendsto D).comp ht).norm)
      (Eventually.of_forall hN)
    have hmul : (n : ℝ)*δ^2 * ‖rayleigh v D‖ ≤ (n : ℝ)*δ^2 * (e*E) :=
      hlim.trans_eq (by dsimp [e]; ring)
    have h := (mul_le_mul_iff_right₀ (by positivity : 0 < (n : ℝ)*δ^2)).mp hmul
    rw [← heq]
    exact (Complex.abs_re_le_norm _).trans h
  constructor
  · apply sub_nonneg.mp (nonneg_of_ray (hD.sub hsa.neg) _)
    intro v
    simp only [sub_neg_eq_add, map_add, Complex.add_re, map_smul, Complex.smul_re, smul_eq_mul]
    linarith [(abs_le.mp (hbound v)).1]
  · apply sub_nonneg.mp (nonneg_of_ray (hsa.sub hD) _)
    intro v
    simp only [map_sub, map_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul]
    linarith [(abs_le.mp (hbound v)).2]

end
end SquareRootBoundary.FullPass
