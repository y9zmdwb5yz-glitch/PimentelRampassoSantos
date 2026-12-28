module

public import PimentelRampassoSantos.Average

@[expose] public section

/-!
# Weakly harmonic functions

Continuous bounded weakly harmonic functions are reproduced by averaging against a smooth kernel. Hence
they are smooth and harmonic, and they have a second-order Taylor expansion with trace-free quadratic
part and a cubic remainder, controlled by the supremum of the function.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Convolution

namespace PimentelRampassoSantos

variable {d : ℕ}

/-! ### Taylor expansion of smooth compactly supported functions -/

lemma taylor_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E d → G}
    (hg : Differentiable ℝ g) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w z, ‖fderiv ℝ g (w + z) - fderiv ℝ g w‖ ≤ C * ‖z‖) (w z : E d) :
    ‖g (w + z) - g w - fderiv ℝ g w z‖ ≤ C * ‖z‖ ^ 2 := by
  have := (convex_closedBall w ‖z‖).norm_image_sub_le_of_norm_fderiv_le' (f := g) (𝕜 := ℝ)
    (φ := fderiv ℝ g w) (C := C * ‖z‖) (x := w) (y := w + z) (fun x _ => hg x) (fun x hx => by
      have h1 := h w (x - w)
      rw [add_sub_cancel] at h1
      refine h1.trans ?_
      gcongr
      simpa [dist_eq_norm] using hx) (mem_closedBall_self (norm_nonneg _)) (by simp)
  rw [add_sub_cancel_left] at this
  exact this.trans (by rw [sq, mul_assoc])

lemma lipschitz_of_compact {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E d → G}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∃ C, 0 < C ∧ ∀ w z, ‖g (w + z) - g w‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ)
  refine ⟨max C 1, by positivity, fun w z => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := g) (𝕜 := ℝ) (C := max C 1) (x := w)
    (y := w + z) (fun x _ => (hg.differentiable (by simp)) x)
    (fun x _ => (hC x).trans (le_max_left _ _)) (mem_univ _) (mem_univ _)
  simpa using this

lemma pd_pd_eq {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin d) (w : E d) :
    pd i (pd j f) w = fderiv ℝ (fderiv ℝ f) w (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable (by simp)
  have h2 := (h1 w).hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ) : E d) w)
  rw [pd_eq (f := pd j f) h2]
  simp

lemma pd_symm {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin d) (w : E d) :
    pd i (pd j f) w = pd j (pd i f) w := by
  rw [pd_pd_eq hf, pd_pd_eq hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma taylor_two {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ C, 0 < C ∧ ∀ w y : E d, |f (w + y) - f w - ∑ i, y i * pd i f w
      - (1 / 2) * ∑ i, ∑ j, pd i (pd j f) w * y i * y j| ≤ C * ‖y‖ ^ 3 := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by simp)
  obtain ⟨C, hC0, hC⟩ := lipschitz_of_compact (h2.of_le (by simp)) ((hc.fderiv ℝ).fderiv ℝ)
  have h3 := taylor_one (h1.differentiable (by simp)) hC0.le hC
  refine ⟨C, hC0, fun w y => ?_⟩
  set A := fderiv ℝ (fderiv ℝ f) w with hA
  have hsym : ∀ u v, A u v = A v u := fun u v => (hf.contDiffAt.isSymmSndFDerivAt (by simp)) u v
  let R : E d → ℝ := fun z => f (w + z) - fderiv ℝ f w z - (1 / 2) * A z z
  have hR : ∀ z, HasFDerivAt R (fderiv ℝ f (w + z) - fderiv ℝ f w - A z) z := by
    intro z
    have e1 : HasFDerivAt (fun z => f (w + z)) (fderiv ℝ f (w + z)) z := by
      have := ((hf.differentiable (by simp)) (w + z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_add w)
      exact HasFDerivAt.congr_fderiv (f := fun z => f (w + z)) this (by ext; simp)
    have e2 := (A.hasFDerivAt (x := z)).clm_apply (hasFDerivAt_id z)
    refine ((e1.sub (fderiv ℝ f w).hasFDerivAt).sub (e2.const_mul (1 / 2))).congr_fderiv ?_
    ext v
    simp [hsym v z]; ring
  have := (convex_closedBall (0 : E d) ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := R) (C := C * ‖y‖ ^ 2) (x := 0) (y := y) (fun x _ => (hR x).hasFDerivWithinAt)
    (fun x hx => (h3 w x).trans (by
      have : ‖x‖ ≤ ‖y‖ := by simpa using hx
      gcongr)) (mem_closedBall_self (norm_nonneg _)) (by simp)
  have e3 : ∑ i, y i * pd i f w = fderiv ℝ f w y := (clm_eq_sum _ _).symm
  have e4 : ∑ i, ∑ j, pd i (pd j f) w * y i * y j = A y y := by
    have : A y y = ∑ i, y i * ∑ j, y j * A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      have h5 := clm_eq_sum (((ContinuousLinearMap.apply ℝ ℝ) y).comp A) y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h5
      rw [h5]
      exact Finset.sum_congr rfl fun i _ => by rw [clm_eq_sum (A _) y]
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pd_pd_eq hf]; ring
  rw [e3, e4]
  simp only [R, Real.norm_eq_abs, sub_zero, map_zero, add_zero, mul_zero] at this
  calc _ = |f (w + y) - fderiv ℝ f w y - 1 / 2 * A y y - f w| := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

/-! ### Convolutions -/

/-- `∫_Ω h(x) κ(y - x) dx`. -/
noncomputable def conv (Ω : Set (E d)) (h κ : E d → ℝ) (y : E d) : ℝ := ∫ x in Ω, h x * κ (y - x)

lemma conv_eq {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (h κ : E d → ℝ) :
    conv Ω h κ = (Ω.indicator h) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] κ := by
  funext y
  rw [convolution_def, conv, ← integral_indicator hΩ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ω <;> simp [hx]

lemma contDiff_conv {Ω : Set (E d)} (hΩ : MeasurableSet Ω) {h κ : E d → ℝ} (hh : IntegrableOn h Ω)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ) : ContDiff ℝ (⊤ : ℕ∞) (conv Ω h κ) := by
  rw [conv_eq hΩ]
  exact hc.contDiff_convolution_right _ ((integrable_indicator_iff hΩ).2 hh).locallyIntegrable hκ

lemma pd_conv {Ω : Set (E d)} (hΩ : MeasurableSet Ω) {h κ : E d → ℝ} (hh : IntegrableOn h Ω)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ) (i : Fin d) :
    pd i (conv Ω h κ) = conv Ω h (pd i κ) := by
  funext y
  have hl := ((integrable_indicator_iff hΩ).2 hh).locallyIntegrable
  rw [conv_eq hΩ, conv_eq hΩ, pd_eq (hc.hasFDerivAt_convolution_right _ hl (hκ.of_le (by simp)) y),
    convolution_precompR_apply _ hl (hc.fderiv ℝ) (hκ.continuous_fderiv (by simp))]
  rfl

lemma integrableOn_conv {Ω : Set (E d)} {h κ : E d → ℝ} (hh : IntegrableOn h Ω) (hκ : Continuous κ)
    (hc : HasCompactSupport κ) (y : E d) : IntegrableOn (fun x => h x * κ (y - x)) Ω := by
  obtain ⟨C, _, hC⟩ := exists_bound hκ hc
  exact IntegrableOn.mul_cont hh (by fun_prop) fun x => hC _

lemma lap_conv {Ω : Set (E d)} (hΩ : MeasurableSet Ω) {h κ : E d → ℝ} (hh : IntegrableOn h Ω)
    (hκ : IsTestFunction univ κ) : lap (conv Ω h κ) = conv Ω h (lap κ) := by
  funext y
  unfold lap
  simp only [pd_conv hΩ hh hκ.smooth hκ.compact, pd_conv hΩ hh (hκ.pd _).smooth (hκ.pd _).compact]
  unfold conv
  rw [← integral_finsetSum _ fun i _ => integrableOn_conv hh ((hκ.pd i).pd i).smooth.continuous
    ((hκ.pd i).pd i).compact y]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Finset.mul_sum])

/-- The normalized kernel at scale `s`. -/
noncomputable def kap (s : ℝ) (z : E d) : ℝ := (mass d)⁻¹ * ((s ^ d)⁻¹ * ker (s⁻¹ • z))

lemma kap_zero {s : ℝ} (hs : 0 < s) {z : E d} (hz : z ∉ ball 0 s) : kap s z = 0 := by
  have := norm_rescale (y := (0 : E d)) hs hz
  rw [sub_zero] at this
  simp [kap, ker_zero this]

lemma tsupport_kap {s : ℝ} (hs : 0 < s) : tsupport (kap (d := d) s) ⊆ closedBall 0 s :=
  closure_minimal (fun x hx => by
    by_contra h; exact hx (kap_zero hs fun h' => h (ball_subset_closedBall h'))) isClosed_closedBall

lemma isTestFunction_kap {s : ℝ} (hs : 0 < s) : IsTestFunction univ (kap (d := d) s) := by
  refine ⟨?_, (isCompact_closedBall 0 s).of_isClosed_subset (isClosed_tsupport _) (tsupport_kap hs),
    subset_univ _⟩
  exact contDiff_const.mul (contDiff_const.mul (contDiff_ker.comp (by fun_prop)))

lemma kap_neg (s : ℝ) (z : E d) : kap s (-z) = kap s z := by simp [kap, ker_neg]

variable {Ω : Set (E d)} {h : E d → ℝ} {M : ℝ}

/-- The reproducing property. -/
lemma Sol.repr (hd : 1 ≤ d) (hh : Sol Ω 0 h M 0) {y : E d} {s : ℝ} (hs : 0 < s)
    (hsub : closedBall y s ⊆ Ω) : h y = conv Ω h (kap s) y := by
  have h1 := hh.abs_avg_sub_le le_rfl hs hsub
  rw [zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at h1
  have h2 : conv Ω h (kap s) y = (mass d)⁻¹ * avg Ω h y s := by
    unfold conv avg
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← neg_sub, kap_neg, kap]; ring
  rw [h2, h1, inv_mul_cancel_left₀ (mass_pos hd).ne']

lemma conv_lap_eq_zero (he : IsWeakPoisson Ω 0 h) {κ : E d → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    {s : ℝ} (hc : tsupport κ ⊆ closedBall 0 s) {y : E d} (hsub : closedBall y s ⊆ Ω) :
    conv Ω h (lap κ) y = 0 := by
  have h1 : tsupport (fun x => κ ((-1 : ℝ) • (x - y))) ⊆ closedBall y s := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have : (-1 : ℝ) • (x - y) ∈ closedBall (0 : E d) s := hc (subset_tsupport _ hx)
    simpa [dist_eq_norm, norm_sub_rev] using this
  have h2 := he (fun x => κ ((-1 : ℝ) • (x - y))) ⟨hκ.comp (by fun_prop),
    (isCompact_closedBall y s).of_isClosed_subset (isClosed_tsupport _) h1, h1.trans hsub⟩
  rw [lap_comp_affine hκ] at h2
  simpa [conv] using h2

lemma lap_congr {f g : E d → ℝ} {y : E d} (h : f =ᶠ[𝓝 y] g) : lap f y = lap g y := by
  have h1 : ∀ i, pd i f =ᶠ[𝓝 y] pd i g := fun i => by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
    simp [pd, hx]
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (h1 i).fderiv_eq (𝕜 := ℝ)
  unfold pd at this ⊢; rw [this]

/-- Weakly harmonic functions are smooth and harmonic. -/
lemma Sol.isHarmonicIn (hd : 1 ≤ d) (hh : Sol Ω 0 h M 0) : IsHarmonicIn Ω h := by
  have key : ∀ y ∈ Ω, ∃ s > 0, closedBall y s ⊆ Ω ∧ h =ᶠ[𝓝 y] conv Ω h (kap s) := by
    intro y hy
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hh.isOpen y hy
    refine ⟨r / 3, by positivity, (closedBall_subset_ball (by linarith)).trans hr', ?_⟩
    filter_upwards [ball_mem_nhds y (by positivity : 0 < r / 3)] with x hx
    refine hh.repr hd (by positivity) (fun z hz => hr' ?_)
    have h1 := dist_triangle z x y
    simp only [mem_ball, mem_closedBall] at *
    linarith
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨s, hs, _, he⟩ := key y hy
    exact ((contDiff_conv hh.isOpen.measurableSet hh.integrableOn (isTestFunction_kap hs).smooth
      (isTestFunction_kap hs).compact).contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
  · obtain ⟨s, hs, hsub, he⟩ := key y hy
    rw [lap_congr he, lap_conv hh.isOpen.measurableSet hh.integrableOn (isTestFunction_kap hs)]
    exact conv_lap_eq_zero hh.eq (isTestFunction_kap hs).smooth (tsupport_kap hs) hsub

lemma abs_conv_le (hh : Sol Ω 0 h M 0) (hM : 0 ≤ M) {κ : E d → ℝ} {C : ℝ}
    (hκ : ∀ z, |κ z| ≤ C) (y : E d) : |conv Ω h κ y| ≤ M * C * volume.real Ω := by
  refine norm_setIntegral_le_of_norm_le_const (f := fun x => h x * κ (y - x)) hh.finite.lt_top
    fun x hx => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hh.bound x hx) (hκ _) (abs_nonneg _) hM

lemma integral_combine {μ : Measure (E d)} {f f₁ f₂ f₃ : E d → ℝ} (h : Integrable f μ)
    (h1 : Integrable f₁ μ) (h2 : Integrable f₂ μ) (h3 : Integrable f₃ μ) :
    (∫ x, f x ∂μ) - ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + ∫ x, f₃ x ∂μ)
      = ∫ x, (f x - (f₁ x + f₂ x + f₃ x)) ∂μ := by
  have h12 : Integrable (fun x => f₁ x + f₂ x) μ := h1.add h2
  have h123 : Integrable (fun x => f₁ x + f₂ x + f₃ x) μ := h12.add h3
  rw [integral_sub h h123, integral_add h12 h3, integral_add h1 h2]

/-- **Taylor expansion of harmonic functions** in `B_{1/2}`, with a constant depending only on `d`. -/
lemma harmonic_taylor (hd : 1 ≤ d) : ∃ C, 0 < C ∧ ∀ (h : E d → ℝ) (M : ℝ), 0 ≤ M →
    Sol (ball 0 (1 / 2)) 0 h M 0 → ∃ (a : ℝ) (b : E d) (A : Matrix (Fin d) (Fin d) ℝ),
      A.IsSymm ∧ A.trace = 0 ∧ |a| + ‖b‖ + ∑ i, ∑ j, |A i j| ≤ C * M ∧
      ∀ y ∈ ball (0 : E d) (1 / 4), |h y - quadPoly a b A y| ≤ C * M * ‖y‖ ^ 3 := by
  have hs : (0 : ℝ) < 1 / 8 := by norm_num
  set κ : E d → ℝ := kap (1 / 8) with hκ
  have tκ : IsTestFunction univ κ := isTestFunction_kap hs
  obtain ⟨C0, hC0, hT⟩ := taylor_two tκ.smooth tκ.compact
  obtain ⟨C1, hC1, h1⟩ := exists_bound tκ.smooth.continuous tκ.compact
  have h2' : ∀ i, ∃ C, 0 < C ∧ ∀ z, |pd i κ z| ≤ C := fun i =>
    exists_bound (tκ.pd i).smooth.continuous (tκ.pd i).compact
  have h3' : ∀ i j, ∃ C, 0 < C ∧ ∀ z, |pd i (pd j κ) z| ≤ C := fun i j =>
    exists_bound ((tκ.pd j).pd i).smooth.continuous ((tκ.pd j).pd i).compact
  choose C2 hC2 h2 using h2'
  choose C3 hC3 h3 using h3'
  set V := volume.real (ball (0 : E d) (1 / 2)) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have s2 : 0 ≤ ∑ i, C2 i := Finset.sum_nonneg fun i _ => (hC2 i).le
  have s3 : 0 ≤ ∑ i, ∑ j, C3 i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hC3 i j).le
  refine ⟨(C0 + C1 + (∑ i, C2 i) + ∑ i, ∑ j, C3 i j) * V + 1, by positivity, fun h M hM hh => ?_⟩
  set Ω := ball (0 : E d) (1 / 2) with hΩ
  let b : E d := WithLp.toLp 2 fun i => conv Ω h (pd i κ) 0
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j => conv Ω h (pd i (pd j κ)) 0
  have hi := hh.integrableOn
  refine ⟨conv Ω h κ 0, b, A, ?_, ?_, ?_, ?_⟩
  · ext i j
    exact congrArg (fun g => conv Ω h g 0) (funext fun z => pd_symm tκ.smooth j i z)
  · have e : A.trace = conv Ω h (lap κ) 0 := by
      simp only [Matrix.trace, Matrix.diag, A]
      unfold conv lap
      rw [← integral_finsetSum _ fun i _ => integrableOn_conv hi ((tκ.pd i).pd i).smooth.continuous
        ((tκ.pd i).pd i).compact 0]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Finset.mul_sum])
    rw [e]
    exact conv_lap_eq_zero hh.eq tκ.smooth (tsupport_kap hs)
      (closedBall_subset_ball (by norm_num))
  · have e1 := abs_conv_le hh hM h1 0
    have e2 : ‖b‖ ≤ ∑ i, M * C2 i * V := by
      have : b = ∑ i, (conv Ω h (pd i κ) 0) • (EuclideanSpace.single i (1 : ℝ) : E d) := by
        ext j; simp [b, Finset.sum_apply, Pi.single_apply]
      rw [this]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]; simpa using abs_conv_le hh hM (h2 i) 0
    have e3 : ∑ i, ∑ j, |A i j| ≤ ∑ i, ∑ j, M * C3 i j * V :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_conv_le hh hM (h3 i j) 0
    simp only [← Finset.sum_mul, ← Finset.mul_sum] at e2 e3
    have : 0 ≤ C0 * V * M := by positivity
    nlinarith
  · intro y hy
    have hy' : ‖y‖ < 1 / 4 := by simpa using hy
    have e1 : h y = conv Ω h κ y := by
      refine hh.repr hd hs fun z hz => ?_
      have h1 := norm_sub_norm_le z y
      simp only [mem_closedBall, dist_eq_norm] at hz
      simp only [hΩ, mem_ball_zero_iff]; linarith
    have i1 := fun y => integrableOn_conv hi tκ.smooth.continuous tκ.compact y
    have i2 := fun i => integrableOn_conv hi (tκ.pd i).smooth.continuous (tκ.pd i).compact 0
    have i3 := fun i j => integrableOn_conv hi ((tκ.pd j).pd i).smooth.continuous ((tκ.pd j).pd i).compact 0
    have e2 : h y - quadPoly (conv Ω h κ 0) b A y = ∫ x in Ω, h x * (κ (0 - x + y) - κ (0 - x)
        - ∑ i, y i * pd i κ (0 - x) - (1 / 2) * ∑ i, ∑ j, pd i (pd j κ) (0 - x) * y i * y j) := by
      have q : quadPoly (conv Ω h κ 0) b A y = (∫ x in Ω, h x * κ (0 - x))
          + (∫ x in Ω, ∑ i, y i * (h x * pd i κ (0 - x)))
          + ∫ x in Ω, (1 / 2) * ∑ i, ∑ j, (y i * y j) * (h x * pd i (pd j κ) (0 - x)) := by
        rw [integral_finsetSum _ fun i _ => (i2 i).const_mul (y i), integral_const_mul,
          integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i3 i j).const_mul _]
        unfold quadPoly
        congr 1
        · congr 1
          simp only [integral_const_mul]
          simp [PiLp.inner_apply, b, conv]
        · congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => (i3 i j).const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul]; simp only [A, conv]; ring
      have j2 : IntegrableOn (fun x => ∑ i, y i * (h x * pd i κ (0 - x))) Ω :=
        integrable_finsetSum _ fun i _ => (i2 i).const_mul (y i)
      have j3 : IntegrableOn (fun x => (1 / 2) * ∑ i, ∑ j, (y i * y j) * (h x * pd i (pd j κ) (0 - x))) Ω :=
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (i3 i j).const_mul _).const_mul _
      rw [e1, q, conv, integral_combine (i1 y) (i1 0) j2 j3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have t1 : ∑ i, y i * (h x * pd i κ (0 - x)) = h x * ∑ i, y i * pd i κ (0 - x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have t2 : ∑ i, ∑ j, (y i * y j) * (h x * pd i (pd j κ) (0 - x))
          = h x * ∑ i, ∑ j, pd i (pd j κ) (0 - x) * y i * y j := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have t3 : 0 - x + y = y - x := by abel
      simp only [t1, t2, t3]
      ring
    rw [e2]
    have e3 : |∫ x in Ω, h x * (κ (0 - x + y) - κ (0 - x)
        - ∑ i, y i * pd i κ (0 - x) - (1 / 2) * ∑ i, ∑ j, pd i (pd j κ) (0 - x) * y i * y j)|
        ≤ M * (C0 * ‖y‖ ^ 3) * V := by
      refine norm_setIntegral_le_of_norm_le_const (f := fun x => h x * (κ (0 - x + y) - κ (0 - x)
        - ∑ i, y i * pd i κ (0 - x) - (1 / 2) * ∑ i, ∑ j, pd i (pd j κ) (0 - x) * y i * y j))
        hh.finite.lt_top fun x hx => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hh.bound x hx) (hT _ _) (abs_nonneg _) hM
    refine e3.trans ?_
    have p : 0 ≤ M * ‖y‖ ^ 3 := by positivity
    have : C0 * V ≤ (C0 + C1 + (∑ i, C2 i) + ∑ i, ∑ j, C3 i j) * V + 1 := by nlinarith
    calc _ = C0 * V * (M * ‖y‖ ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this p
      _ = _ := by ring

end PimentelRampassoSantos
