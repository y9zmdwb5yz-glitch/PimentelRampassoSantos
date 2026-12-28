module

public import PimentelRampassoSantos.Kernel

@[expose] public section

/-!
# Averages of solutions of Poisson's equation

For a bounded weak solution of `-Δu = F` in `Ω`, the average of `u` around `y` at scale `s` against the
kernel `ker` differs from `mass d * u y` by at most `N * vb d * s ^ 2`, where `|F| ≤ N`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

/-- A continuous weak solution of `-Δu = F` in an open set of finite measure, with `|u| ≤ M` and
`|F| ≤ N`. -/
structure Sol (Ω : Set (E d)) (F u : E d → ℝ) (M N : ℝ) : Prop where
  isOpen : IsOpen Ω
  finite : volume Ω ≠ ⊤
  cont : ContinuousOn u Ω
  bound : ∀ x ∈ Ω, |u x| ≤ M
  source : LinfBound Ω N F
  eq : IsWeakPoisson Ω F u

variable {Ω : Set (E d)} {F u : E d → ℝ} {M N : ℝ}

lemma integrableOn_of_bdd (h1 : IsOpen Ω) (h2 : volume Ω ≠ ⊤) (h3 : ContinuousOn u Ω)
    (h4 : ∀ x ∈ Ω, |u x| ≤ M) : IntegrableOn u Ω :=
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using h2.lt_top⟩
  Integrable.of_bound (h3.aestronglyMeasurable h1.measurableSet) M
    ((ae_restrict_iff' h1.measurableSet).2 (Eventually.of_forall h4))

lemma Sol.integrableOn (h : Sol Ω F u M N) : IntegrableOn u Ω :=
  integrableOn_of_bdd h.isOpen h.finite h.cont h.bound

lemma LinfBound.integrableOn (h : LinfBound Ω N F) (h2 : volume Ω ≠ ⊤) :
    IntegrableOn F Ω :=
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using h2.lt_top⟩
  Integrable.of_bound h.1 N h.2

lemma IntegrableOn.mul_cont {u g : E d → ℝ} (hu : IntegrableOn u Ω) (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : IntegrableOn (fun x => u x * g x) Ω :=
  Integrable.mul_bdd (c := C) hu hg.aestronglyMeasurable (Eventually.of_forall fun x => by simpa using hC x)

/-- The average at scale `s` around `y`. -/
noncomputable def avg (Ω : Set (E d)) (u : E d → ℝ) (y : E d) (s : ℝ) : ℝ :=
  ∫ x in Ω, u x * ((s ^ d)⁻¹ * ker (s⁻¹ • (x - y)))

/-- Its derivative in `s`. -/
noncomputable def avg' (Ω : Set (E d)) (u : E d → ℝ) (y : E d) (s : ℝ) : ℝ :=
  ∫ x in Ω, u x * ((s ^ (d + 1))⁻¹ * lap bump (s⁻¹ • (x - y)))

lemma hasDerivAt_avg (hu : IntegrableOn u Ω) (y : E d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (avg Ω u y) (avg' Ω u y s) s := by
  have cl : Continuous (lap (bump (d := d))) := (contDiff_lap contDiff_bump).continuous
  have ck : Continuous (ker (d := d)) := contDiff_ker.continuous
  obtain ⟨C, hC0, hC⟩ := exists_bound cl hasCompactSupport_lap_bump
  obtain ⟨C', hC0', hC'⟩ := exists_bound ck hasCompactSupport_ker
  have hmeas : ∀ t : ℝ, Continuous fun x : E d => (t ^ d)⁻¹ * ker (t⁻¹ • (x - y)) := fun t => by
    fun_prop
  have hmeas' : ∀ t : ℝ, Continuous fun x : E d => (t ^ (d + 1))⁻¹ * lap bump (t⁻¹ • (x - y)) :=
    fun t => by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => u x * ((t ^ d)⁻¹ * ker (t⁻¹ • (x - y))))
    (F' := fun t x => u x * ((t ^ (d + 1))⁻¹ * lap bump (t⁻¹ • (x - y))))
    (bound := fun x => |u x| * (((s / 2) ^ (d + 1))⁻¹ * C))
    (s := Ioi (s / 2)) (Ioi_mem_nhds (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun t => hu.aestronglyMeasurable.mul (hmeas t).aestronglyMeasurable
  · refine IntegrableOn.mul_cont hu (hmeas s) (C := (s ^ d)⁻¹ * C') fun x => ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC' _) (by positivity)
  · exact hu.aestronglyMeasurable.mul (hmeas' s).aestronglyMeasurable
  · refine Eventually.of_forall fun x t ht => ?_
    have ht' : s / 2 < t := ht
    have h0 : 0 < s / 2 := by linarith
    have h1 : 0 < t := h0.trans ht'
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t ^ (d + 1))⁻¹)]
    gcongr
    exact hC _
  · exact Integrable.mul_const (Integrable.abs hu) _
  · refine Eventually.of_forall fun x t ht => ?_
    have h1 : 0 < t := lt_trans (by linarith) (ht : s / 2 < t)
    exact (hasDerivAt_kernel (x - y) h1).const_mul (u x)

lemma norm_rescale {y x : E d} {s : ℝ} (hs : 0 < s) (hx : x ∉ ball y s) : 1 ≤ ‖s⁻¹ • (x - y)‖ := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div, le_div_iff₀ hs, one_mul]
  simpa [dist_eq_norm] using hx

/-- Rescaled functions supported in the unit ball are test functions. -/
lemma isTestFunction_rescale {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (h0 : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    {y : E d} {s : ℝ} (hs : 0 < s) (hsub : closedBall y s ⊆ Ω) :
    IsTestFunction Ω (fun x => f (s⁻¹ • (x - y))) := by
  have h1 : tsupport (fun x => f (s⁻¹ • (x - y))) ⊆ closedBall y s :=
    closure_minimal (fun x hx => by
      by_contra h
      exact hx (h0 _ (norm_rescale hs fun h' => h (ball_subset_closedBall h')))) isClosed_closedBall
  refine ⟨hf.comp (by fun_prop), ?_, h1.trans hsub⟩
  exact (isCompact_closedBall y s).of_isClosed_subset (isClosed_tsupport _) h1

lemma setIntegral_bound {g : E d → ℝ} {B : ℝ} (hB : 0 ≤ B) (_ : IsOpen Ω) {y : E d} {s : ℝ} (hs : 0 < s)
    (hg : ∀ᵐ x ∂(volume.restrict Ω), |g x| ≤ (ball y s).indicator (fun _ => B) x) :
    |∫ x in Ω, g x| ≤ B * (s ^ d * vb d) := by
  have hi : Integrable ((ball y s).indicator fun _ : E d => B) := by
    rw [integrable_indicator_iff measurableSet_ball]; exact integrableOn_const measure_ball_lt_top.ne
  calc |∫ x in Ω, g x| ≤ ∫ x in Ω, (ball y s).indicator (fun _ => B) x :=
        norm_integral_le_of_norm_le (f := g) hi.integrableOn hg
    _ ≤ ∫ x, (ball y s).indicator (fun _ => B) x :=
        setIntegral_le_integral hi (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => hB) x)
    _ = B * (s ^ d * vb d) := by
        rw [integral_indicator measurableSet_ball, ← volume_real_ball y hs]; simp [mul_comm]

lemma Sol.abs_avg'_le (h : Sol Ω F u M N) (hN : 0 ≤ N) {y : E d} {s : ℝ} (hs : 0 < s)
    (hsub : closedBall y s ⊆ Ω) : |avg' Ω u y s| ≤ N * vb d * s := by
  have h1 := h.eq _ (isTestFunction_rescale contDiff_bump (fun _ => bump_zero) hs hsub)
  rw [lap_comp_affine contDiff_bump] at h1
  have h2 : avg' Ω u y s = (s ^ (d + 1))⁻¹ * s ^ 2 *
      ∫ x in Ω, u x * (s⁻¹ ^ 2 * lap bump (s⁻¹ • (x - y))) := by
    unfold avg'
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; field_simp
  have h3 : |∫ x in Ω, F x * bump (s⁻¹ • (x - y))| ≤ N * (s ^ d * vb d) := by
    refine setIntegral_bound hN h.isOpen (y := y) hs ?_
    filter_upwards [h.source.2] with x hx
    by_cases hxb : x ∈ ball y s
    · rw [indicator_of_mem hxb, abs_mul]
      calc _ ≤ N * 1 := mul_le_mul hx (abs_bump_le _) (abs_nonneg _) hN
        _ = N := mul_one N
    · rw [indicator_of_notMem hxb, bump_zero (norm_rescale hs hxb)]; simp
  rw [h2, h1, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc _ ≤ (s ^ (d + 1))⁻¹ * s ^ 2 * (N * (s ^ d * vb d)) := by gcongr
    _ = _ := by rw [pow_succ s d]; field_simp

lemma kernel_setIntegral {y : E d} {s : ℝ} (hs : 0 < s) (hsub : ball y s ⊆ Ω) :
    ∫ x in Ω, (s ^ d)⁻¹ * ker (s⁻¹ • (x - y)) = mass d := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_rescale _ y hs]; · rfl
  intro x hx
  rw [ker_zero (norm_rescale hs fun h => hx (hsub h)), mul_zero]

lemma integrable_kernel (y : E d) (s : ℝ) :
    ∃ C, ∀ x : E d, |(s ^ d)⁻¹ * ker (s⁻¹ • (x - y))| ≤ C := by
  obtain ⟨C', _, hC'⟩ := exists_bound (contDiff_ker (d := d)).continuous hasCompactSupport_ker
  exact ⟨|(s ^ d)⁻¹| * C', fun x => by rw [abs_mul]; gcongr; exact hC' _⟩

lemma continuous_kernel (y : E d) (s : ℝ) :
    Continuous fun x : E d => (s ^ d)⁻¹ * ker (s⁻¹ • (x - y)) := by
  have ck : Continuous (ker (d := d)) := contDiff_ker.continuous
  fun_prop

lemma tendsto_avg (hu : IntegrableOn u Ω) (hΩ : IsOpen Ω) (h2 : volume Ω ≠ ⊤) (hc : ContinuousOn u Ω)
    {y : E d} (hy : y ∈ Ω) : Tendsto (avg Ω u y) (𝓝[>] 0) (𝓝 (mass d * u y)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound (contDiff_ker (d := d)).continuous hasCompactSupport_ker
  have hv := vb_pos (d := d)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcy : ContinuousAt u y := hc.continuousAt (hΩ.mem_nhds hy)
  obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1 hcy (ε / (2 * (C * vb d))) (by positivity)
  obtain ⟨r2, hr2, hr2'⟩ := Metric.isOpen_iff.1 hΩ y hy
  refine ⟨min r r2, by positivity, fun {s} hs hsr => ?_⟩
  have hs0 : 0 < s := hs
  have hsr' : s < min r r2 := by simpa [abs_of_pos hs0] using hsr
  have hsub : ball y s ⊆ Ω := (ball_subset_ball (hsr'.le.trans (min_le_right _ _))).trans hr2'
  obtain ⟨C2, hC2⟩ := integrable_kernel y s
  have e : avg Ω u y s - mass d * u y
      = ∫ x in Ω, (u x - u y) * ((s ^ d)⁻¹ * ker (s⁻¹ • (x - y))) := by
    rw [← kernel_setIntegral hs0 hsub, mul_comm, ← integral_const_mul, avg, ← integral_sub]
    · exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    · exact IntegrableOn.mul_cont hu (continuous_kernel y s) hC2
    · exact IntegrableOn.mul_cont (integrableOn_const h2) (continuous_kernel y s) hC2
  rw [Real.dist_eq, e]
  refine (setIntegral_bound (B := ε / (2 * (C * vb d)) * ((s ^ d)⁻¹ * C)) (by positivity) hΩ (y := y)
    hs0 ?_).trans_lt ?_
  · refine Eventually.of_forall fun x => ?_
    by_cases hxb : x ∈ ball y s
    · rw [indicator_of_mem hxb, abs_mul]
      have h3 : dist x y < r := lt_of_lt_of_le hxb (hsr'.le.trans (min_le_left _ _))
      refine mul_le_mul (hr' h3).le ?_ (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      gcongr; exact hC _
    · rw [indicator_of_notMem hxb, ker_zero (norm_rescale hs0 hxb)]; simp
  · field_simp
    norm_num

/-- The average is close to the value at the centre. -/
lemma Sol.abs_avg_sub_le (h : Sol Ω F u M N) (hN : 0 ≤ N) {y : E d} {s : ℝ} (hs : 0 < s)
    (hsub : closedBall y s ⊆ Ω) : |avg Ω u y s - mass d * u y| ≤ N * vb d * s ^ 2 := by
  have hy : y ∈ Ω := hsub (mem_closedBall_self hs.le)
  have hv := vb_pos (d := d)
  have hlim := (tendsto_avg h.integrableOn h.isOpen h.finite h.cont hy).const_sub (avg Ω u y s)
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with t ht
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := avg Ω u y) (f' := avg' Ω u y)
    (C := N * vb d * s) (s := Icc t s) (x := t) (y := s)
    (fun x hx => (hasDerivAt_avg h.integrableOn y (ht.1.trans_le hx.1)).hasDerivWithinAt)
    (fun x hx => (h.abs_avg'_le hN (ht.1.trans_le hx.1)
      ((closedBall_subset_closedBall hx.2).trans hsub)).trans (by
        have := hx.2; gcongr))
    (convex_Icc _ _) (left_mem_Icc.2 ht.2.le) (right_mem_Icc.2 ht.2.le)
  refine this.trans ?_
  rw [Real.norm_of_nonneg (by linarith [ht.2])]
  have h1 := ht.1
  have : N * vb d * s * (s - t) ≤ N * vb d * s * s := by gcongr; linarith
  linarith [this, sq s, mul_assoc (N * vb d) s s]

end PimentelRampassoSantos
