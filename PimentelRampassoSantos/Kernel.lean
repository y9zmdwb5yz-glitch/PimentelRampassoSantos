module

public import PimentelRampassoSantos.Poisson

@[expose] public section

/-!
# A smooth averaging kernel

`bump z = T (1 - |z|²)`, with `T` the smooth transition function, is a smooth function supported in the
closed unit ball, and `ker z = 2 T' (1 - |z|²)` satisfies `∇ bump = - ker · z`. Hence the derivative in
`s` of the rescaled kernel `s ^ (-d) * ker (z / s)` is `s ^ (-d-1) * (Δ bump) (z / s)`. This identity
plays the role of the mean value property.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

/-! ### Partial derivatives -/

lemma pd_eq {f : E d → ℝ} {f' : E d →L[ℝ] ℝ} {x : E d} (h : HasFDerivAt f f' x) (i : Fin d) :
    pd i f x = f' (EuclideanSpace.single i 1) := by unfold pd; rw [h.fderiv]

lemma clm_eq_sum (T : E d →L[ℝ] ℝ) (z : E d) :
    T z = ∑ i, z i * T (EuclideanSpace.single i 1) := by
  have h : z = ∑ i, z i • (EuclideanSpace.single i (1 : ℝ) : E d) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp

lemma contDiff_pd {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (pd i f) := by
  unfold pd
  exact (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

lemma contDiff_lap {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (lap f) := by
  unfold lap
  exact ContDiff.sum fun i _ => contDiff_pd (contDiff_pd hf i) i

lemma pd_zero_of_notMem {f : E d → ℝ} {x : E d} (hx : x ∉ tsupport f) (i : Fin d) :
    pd i f x = 0 := by
  unfold pd
  have : fderiv ℝ f x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (Function.mem_support.2 h))
  rw [this]; simp

lemma tsupport_pd_subset (f : E d → ℝ) (i : Fin d) : tsupport (pd i f) ⊆ tsupport f :=
  closure_minimal (fun x hx => by
    by_contra h; exact hx (pd_zero_of_notMem h i)) (isClosed_tsupport f)

lemma IsTestFunction.pd {U : Set (E d)} {φ : E d → ℝ} (h : IsTestFunction U φ) (i : Fin d) :
    IsTestFunction U (pd i φ) :=
  ⟨contDiff_pd h.smooth i,
    h.compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_pd_subset φ i),
    (tsupport_pd_subset φ i).trans h.support⟩

lemma lap_zero_of_notMem {f : E d → ℝ} {x : E d} (hx : x ∉ tsupport f) : lap f x = 0 := by
  unfold lap
  exact Finset.sum_eq_zero fun i _ => pd_zero_of_notMem (fun h => hx (tsupport_pd_subset f i h)) i

/-- Affine changes of variables. -/
lemma pd_comp_affine {f : E d → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (y : E d) (i : Fin d) :
    pd i (fun x => f (c • (x - y))) = fun x => c * pd i f (c • (x - y)) := by
  funext x
  have h1 : HasFDerivAt (fun x : E d => c • (x - y)) (c • ContinuousLinearMap.id ℝ (E d)) x :=
    ((hasFDerivAt_id x).sub_const y).const_smul c
  rw [pd_eq (f := fun x => f (c • (x - y))) ((hf (c • (x - y))).hasFDerivAt.comp x h1)]
  simp [pd]

lemma pd_const_mul {f : E d → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (i : Fin d) :
    pd i (fun x => c * f x) = fun x => c * pd i f x := by
  funext x
  rw [pd_eq ((hf x).hasFDerivAt.const_mul c)]; simp [pd]

lemma lap_comp_affine {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) (y : E d) :
    lap (fun x => f (c • (x - y))) = fun x => c ^ 2 * lap f (c • (x - y)) := by
  funext x
  have h1 : Differentiable ℝ f := hf.differentiable (by simp)
  have h2 : ∀ i, Differentiable ℝ (pd i f) := fun i => (contDiff_pd hf i).differentiable (by simp)
  unfold lap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_comp_affine h1, pd_const_mul (f := fun x => pd i f (c • (x - y))) (by
    have := h2 i; fun_prop), pd_comp_affine (h2 i)]
  ring

/-! ### The kernel -/

/-- The profile `T (1 - |z|²)`. -/
noncomputable def bump (z : E d) : ℝ := Real.smoothTransition (1 - ‖z‖ ^ 2)

/-- The averaging kernel `2 T' (1 - |z|²)`. -/
noncomputable def ker (z : E d) : ℝ := 2 * deriv Real.smoothTransition (1 - ‖z‖ ^ 2)

lemma contDiff_st : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff

lemma contDiff_st' : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.1 contDiff_st).2

lemma contDiff_bump : ContDiff ℝ (⊤ : ℕ∞) (bump (d := d)) :=
  contDiff_st.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma contDiff_ker : ContDiff ℝ (⊤ : ℕ∞) (ker (d := d)) :=
  contDiff_const.mul (contDiff_st'.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))

lemma st'_zero {x : ℝ} (hx : x ≤ 0) : deriv Real.smoothTransition x = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Eventually.of_forall fun y => by
    rw [Real.smoothTransition.zero_of_nonpos hx]; exact Real.smoothTransition.nonneg y

lemma bump_zero {z : E d} (hz : 1 ≤ ‖z‖) : bump z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma ker_zero {z : E d} (hz : 1 ≤ ‖z‖) : ker z = 0 := by
  unfold ker; rw [st'_zero (by nlinarith), mul_zero]

lemma ker_nonneg (z : E d) : 0 ≤ ker z :=
  mul_nonneg (by norm_num) (Real.smoothTransition.monotone.deriv_nonneg)

lemma abs_bump_le (z : E d) : |bump z| ≤ 1 := by
  unfold bump
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

lemma ker_neg (z : E d) : ker (-z) = ker z := by simp [ker]

lemma pd_bump (i : Fin d) : pd i (bump (d := d)) = fun z => -(ker z * z i) := by
  funext z
  have h1 : HasFDerivAt (fun z : E d => 1 - ‖z‖ ^ 2) (-(2 • (innerSL ℝ z))) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
  have h2 := ((contDiff_st.differentiable (by simp)) (1 - ‖z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z h1
  rw [pd_eq (f := bump) h2]
  simp [ker, EuclideanSpace.inner_single_right]; ring

lemma lap_bump (z : E d) : lap bump z = -(d * ker z + fderiv ℝ ker z z) := by
  have hk : Differentiable ℝ (ker (d := d)) := contDiff_ker.differentiable (by simp)
  have h : ∀ i, pd i (pd i (bump (d := d))) z = -(ker z + z i * fderiv ℝ ker z (EuclideanSpace.single i 1)) := by
    intro i
    rw [pd_bump]
    have h1 : HasFDerivAt (fun z : E d => z i) (EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ).hasFDerivAt
    rw [pd_eq (f := fun z => -(ker z * z i)) ((hk z).hasFDerivAt.mul h1).neg]
    simp
  unfold lap
  simp only [h]
  rw [clm_eq_sum (fderiv ℝ ker z) z, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  simp

lemma hasCompactSupport_of_zero {f : E d → ℝ} (h : ∀ z, 1 ≤ ‖z‖ → f z = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E d) 1) fun x hx => h x (by
    simp at hx; exact hx.le)

lemma hasCompactSupport_ker : HasCompactSupport (ker (d := d)) :=
  hasCompactSupport_of_zero fun _ => ker_zero

lemma exists_bound {f : E d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C, 0 < C ∧ ∀ z, |f z| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  exact ⟨max C 1, by positivity, fun z => (hC z).trans (le_max_left _ _)⟩

lemma tsupport_bump : tsupport (bump (d := d)) ⊆ closedBall 0 1 :=
  closure_minimal (fun x hx => by
    by_contra h; simp at h; exact hx (bump_zero h.le)) isClosed_closedBall

lemma tsupport_ker : tsupport (ker (d := d)) ⊆ closedBall 0 1 :=
  closure_minimal (fun x hx => by
    by_contra h; simp at h; exact hx (ker_zero h.le)) isClosed_closedBall

lemma hasCompactSupport_lap_bump : HasCompactSupport (lap (bump (d := d))) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E d) 1) fun _ hx =>
    lap_zero_of_notMem fun h => hx (tsupport_bump h)

/-- The evolution identity replacing the mean value property. -/
lemma hasDerivAt_kernel (w : E d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => (s ^ d)⁻¹ * ker (s⁻¹ • w)) ((s ^ (d + 1))⁻¹ * lap bump (s⁻¹ • w)) s := by
  have h1 : HasDerivAt (fun s : ℝ => s⁻¹ • w) ((-(s ^ 2)⁻¹) • w) s :=
    (hasDerivAt_inv hs.ne').smul_const w
  have h2 := ((contDiff_ker.differentiable (by simp)) (s⁻¹ • w)).hasFDerivAt.comp_hasDerivAt s h1
  have h3 : HasDerivAt (fun s : ℝ => (s ^ d)⁻¹) (-(d * s ^ (d - 1)) / (s ^ d) ^ 2) s :=
    (hasDerivAt_pow d s).inv (pow_ne_zero _ hs.ne')
  refine (h3.mul h2).congr_deriv ?_
  have h4 : (d : ℝ) * s ^ (d - 1) * s = d * s ^ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp
    · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h]
  have h5 : -((d : ℝ) * s ^ (d - 1)) / (s ^ d) ^ 2 = -(d * (s ^ (d + 1))⁻¹) := by
    field_simp
    linear_combination (-s ^ d) * h4
  rw [h5, lap_bump]
  have h6 : (-(s ^ 2)⁻¹) • w = (-s⁻¹) • (s⁻¹ • w) := by rw [smul_smul]; congr 1; field_simp
  simp only [Function.comp]
  rw [h6, map_smul, smul_eq_mul]
  field_simp
  ring

/-- Volume of the unit ball. -/
noncomputable def vb (d : ℕ) : ℝ := volume.real (ball (0 : E d) 1)

lemma vb_pos : 0 < vb d := by
  unfold vb
  exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

lemma volume_real_ball (y : E d) {r : ℝ} (hr : 0 < r) : volume.real (ball y r) = r ^ d * vb d := by
  unfold vb
  rw [Measure.real, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Measure.real]

lemma integral_rescale (g : E d → ℝ) (y : E d) {s : ℝ} (hs : 0 < s) :
    ∫ x, (s ^ d)⁻¹ * g (s⁻¹ • (x - y)) = ∫ z, g z := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => g (s⁻¹ • x)) y,
    Measure.integral_comp_inv_smul_of_nonneg _ _ hs.le]
  simp
  field_simp

/-- The total mass of the kernel. -/
noncomputable def mass (d : ℕ) : ℝ := ∫ z : E d, ker z

lemma mass_pos (hd : 1 ≤ d) : 0 < mass d := by
  have hc : Continuous (ker (d := d)) := contDiff_ker.continuous
  unfold mass
  obtain ⟨t, ht, hte⟩ := exists_deriv_eq_slope Real.smoothTransition (zero_lt_one' ℝ)
    Real.smoothTransition.continuous.continuousOn (contDiff_st.differentiable (by simp)).differentiableOn
  rw [Real.smoothTransition.one, Real.smoothTransition.zero] at hte
  have h1 : 0 < ker ((EuclideanSpace.single (⟨0, hd⟩ : Fin d) (√(1 - t)) : E d)) := by
    unfold ker
    have e : ‖(EuclideanSpace.single (⟨0, hd⟩ : Fin d) (√(1 - t)) : E d)‖ ^ 2 = 1 - t := by
      simp [Real.sq_sqrt (by linarith [ht.2] : 0 ≤ 1 - t)]
    rw [e]
    rw [show 1 - (1 - t) = t by ring, hte]; norm_num
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hasCompactSupport_ker
    (fun z => ker_nonneg z) h1.ne'

end PimentelRampassoSantos
