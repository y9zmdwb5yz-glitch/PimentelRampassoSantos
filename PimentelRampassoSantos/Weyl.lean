module

public import PimentelRampassoSantos.Tools

@[expose] public section

/-!
# Weyl's lemma for integrable functions

A weakly harmonic function that is integrable in `B₁` coincides almost everywhere in `B_{1/2}` with its
convolution with a fixed smooth kernel. This gives interior estimates in terms of its `L¹` norm.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

variable {Ω : Set (E d)} {h : E d → ℝ}

lemma avg'_eq_zero (he : IsWeakPoisson Ω 0 h) {y : E d} {s : ℝ} (hs : 0 < s)
    (hsub : closedBall y s ⊆ Ω) : avg' Ω h y s = 0 := by
  have h1 := he _ (isTestFunction_rescale contDiff_bump (fun _ => bump_zero) hs hsub)
  rw [lap_comp_affine contDiff_bump] at h1
  have h2 : avg' Ω h y s = (s ^ (d + 1))⁻¹ * s ^ 2 *
      ∫ x in Ω, h x * (s⁻¹ ^ 2 * lap bump (s⁻¹ • (x - y))) := by
    unfold avg'
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; field_simp
  rw [h2, h1]; simp

lemma avg_const (hh : IntegrableOn h Ω) (he : IsWeakPoisson Ω 0 h) {y : E d} {t s : ℝ} (ht : 0 < t)
    (hts : t ≤ s) (hsub : closedBall y s ⊆ Ω) : avg Ω h y t = avg Ω h y s := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := avg Ω h y) (f' := avg' Ω h y)
    (C := 0) (s := Icc t s) (x := t) (y := s)
    (fun x hx => (hasDerivAt_avg hh y (ht.trans_le hx.1)).hasDerivWithinAt)
    (fun x hx => by rw [avg'_eq_zero he (ht.trans_le hx.1) ((closedBall_subset_closedBall hx.2).trans hsub)]; simp)
    (convex_Icc _ _) (left_mem_Icc.2 hts) (right_mem_Icc.2 hts)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this.symm

lemma ae_tendsto_avg (hd : 1 ≤ d) (hh : IntegrableOn h Ω) (hΩ : IsOpen Ω) :
    ∀ᵐ y, y ∈ Ω → Tendsto (avg Ω h y) (𝓝[>] 0) (𝓝 (mass d * h y)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound (contDiff_ker (d := d)).continuous hasCompactSupport_ker
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (E d) := inferInstance
  set g := Ω.indicator h with hg
  have hgi : Integrable g := (integrable_indicator_iff hΩ.measurableSet).2 hh
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hgi.locallyIntegrable 1]
    with y hy hyΩ
  have h1 := hy (l := 𝓝[>] (0 : ℝ)) (fun _ => y) id tendsto_id
    (by filter_upwards [self_mem_nhdsWithin] with s hs using mem_closedBall_self (by simpa using le_of_lt hs))
  have hgy : g y = h y := indicator_of_mem hyΩ h
  have h2 : Tendsto (fun s => C * vb d * ⨍ x in closedBall y s, ‖g x - g y‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.const_mul (C * vb d)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hv := vb_pos (d := d)
  have ck := continuous_kernel y s
  obtain ⟨C2, hC2⟩ := integrable_kernel y s
  have hker : ∀ x ∉ closedBall y s, ker (s⁻¹ • (x - y)) = 0 := fun x hx =>
    ker_zero (norm_rescale hs0 fun h' => hx (ball_subset_closedBall h'))
  have i1 : Integrable fun x => g x * ((s ^ d)⁻¹ * ker (s⁻¹ • (x - y))) :=
    Integrable.mul_bdd (c := C2) hgi ck.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hC2 x)
  have i0 : Integrable fun x : E d => (s ^ d)⁻¹ * ker (s⁻¹ • (x - y)) := by
    refine ck.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall y s)
      fun x hx => by rw [hker x hx, mul_zero])
  have e1 : avg Ω h y s = ∫ x, g x * ((s ^ d)⁻¹ * ker (s⁻¹ • (x - y))) := by
    rw [avg, ← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω <;> simp [hg, hx]
  have e2 : mass d * h y = ∫ x, g y * ((s ^ d)⁻¹ * ker (s⁻¹ • (x - y))) := by
    rw [integral_const_mul, integral_rescale _ y hs0, hgy, mul_comm]; rfl
  have e3 : avg Ω h y s - mass d * h y
      = ∫ x in closedBall y s, (g x - g y) * ((s ^ d)⁻¹ * ker (s⁻¹ • (x - y))) := by
    rw [e1, e2, ← integral_sub i1 (i0.const_mul _), setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    · intro x hx; rw [hker x hx]; ring
  have hvol : volume.real (closedBall y s) = s ^ d * vb d := by
    rw [← volume_real_ball y hs0, Measure.real, Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball]
  have hint : IntegrableOn (fun x => ‖g x - g y‖) (closedBall y s) :=
    (hgi.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  rw [e3, setAverage_eq, hvol, smul_eq_mul]
  calc ‖∫ x in closedBall y s, (g x - g y) * ((s ^ d)⁻¹ * ker (s⁻¹ • (x - y)))‖
      ≤ ∫ x in closedBall y s, ((s ^ d)⁻¹ * C) * ‖g x - g y‖ := by
        refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun x => ?_)
        rw [norm_mul, mul_comm, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (s ^ d)⁻¹)]
        gcongr; exact hC _
    _ = _ := by rw [integral_const_mul]; field_simp

/-- **Weyl's lemma** in `B_{1/2}`. -/
lemma weyl_ae (hd : 1 ≤ d) (hh : IntegrableOn h (ball 0 1)) (he : IsWeakPoisson (ball 0 1) 0 h) :
    ∀ᵐ y ∂(volume.restrict (ball (0 : E d) (1 / 2))), h y = conv (ball 0 1) h (kap (1 / 4)) y := by
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [ae_tendsto_avg hd hh isOpen_ball] with y hy hyb
  have hyb' : ‖y‖ < 1 / 2 := by simpa using hyb
  have hsub : closedBall y (1 / 4) ⊆ ball (0 : E d) 1 := fun z hz => by
    have h1 := norm_sub_norm_le z y
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]; linarith
  have h1 := hy (hsub (mem_closedBall_self (by norm_num)))
  have h2 : Tendsto (avg (ball 0 1) h y) (𝓝[>] 0) (𝓝 (avg (ball 0 1) h y (1 / 4))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    exact (avg_const hh he ht.1 ht.2.le hsub).symm
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : conv (ball 0 1) h (kap (1 / 4)) y = (mass d)⁻¹ * avg (ball 0 1) h y (1 / 4) := by
    unfold conv avg
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← neg_sub, kap_neg, kap]; ring
  rw [h4, ← h3, inv_mul_cancel_left₀ (mass_pos hd).ne']

/-- Interior estimates in terms of the `L¹` norm. -/
lemma weyl_estimate (hd : 1 ≤ d) : ∃ C, 0 < C ∧ ∀ h : E d → ℝ, IntegrableOn h (ball 0 1) →
    IsWeakPoisson (ball 0 1) 0 h → ∃ c : ℝ, |c| ≤ C * ∫ x in ball 0 1, |h x| ∧
      ∀ᵐ y ∂(volume.restrict (ball (0 : E d) (1 / 2))), |h y - c| ≤ C * (∫ x in ball 0 1, |h x|) * ‖y‖ := by
  have tκ : IsTestFunction univ (kap (d := d) (1 / 4)) := isTestFunction_kap (by norm_num)
  obtain ⟨C1, hC1, h1⟩ := exists_bound tκ.smooth.continuous tκ.compact
  have hκ1 : ContDiff ℝ 1 (kap (d := d) (1 / 4)) := tκ.smooth.of_le (by simp)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) tκ.compact hκ1 one_ne_zero
  refine ⟨C1 + L, by positivity, fun h hh he => ⟨conv (ball 0 1) h (kap (1 / 4)) 0, ?_, ?_⟩⟩
  · have hI : 0 ≤ ∫ x in ball (0 : E d) 1, |h x| := integral_nonneg fun _ => abs_nonneg _
    calc _ ≤ ∫ x in ball (0 : E d) 1, C1 * |h x| := by
          rw [conv, ← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hh.abs.const_mul _) (Eventually.of_forall fun x => ?_)
          rw [norm_mul, mul_comm]; gcongr <;> [exact h1 _; exact le_rfl]
      _ = C1 * ∫ x in ball (0 : E d) 1, |h x| := integral_const_mul _ _
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right L.2
  · filter_upwards [weyl_ae hd hh he] with y hy
    have hI : 0 ≤ ∫ x in ball (0 : E d) 1, |h x| := integral_nonneg fun _ => abs_nonneg _
    rw [hy, conv, conv, ← integral_sub (integrableOn_conv hh tκ.smooth.continuous tκ.compact y)
      (integrableOn_conv hh tκ.smooth.continuous tκ.compact 0)]
    calc _ ≤ ∫ x in ball (0 : E d) 1, (L * ‖y‖) * |h x| := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hh.abs.const_mul _) (Eventually.of_forall fun x => ?_)
          rw [← mul_sub, norm_mul, mul_comm]
          gcongr
          · have := hL.norm_sub_le (y - x) (0 - x)
            simpa using this
          · exact le_rfl
      _ = L * (∫ x in ball (0 : E d) 1, |h x|) * ‖y‖ := by rw [integral_const_mul]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC1.le

end PimentelRampassoSantos
