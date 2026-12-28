module

public import PimentelRampassoSantos.Rescale

@[expose] public section

/-!
# The `C¹` representative and interior estimates

Lemma 1 gives estimates in `B_{1/2}` for normalized solutions. Scaling and patching give a representative of
class `C¹` in `B₁`, and estimates in `B_{19/20}`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

lemma LinfBound.pointwise {f : E d → ℝ} {N : ℝ} (h : LinfBound (ball 0 1) N f)
    (hf : ContinuousOn f (ball 0 1)) : ∀ x ∈ ball (0 : E d) 1, |f x| ≤ N := by
  have h1 : (fun x => max |f x| N) =ᵐ[volume.restrict (ball 0 1)] fun _ => N :=
    h.2.mono fun x hx => max_eq_right hx
  intro x hx
  have := Measure.eqOn_open_of_ae_eq h1 isOpen_ball (hf.abs.sup continuousOn_const) continuousOn_const hx
  exact max_eq_right_iff.1 this

lemma LinfBound.of_pointwise {f : E d → ℝ} {N : ℝ} (h : ∀ x ∈ ball (0 : E d) 1, |f x| ≤ N)
    (hf : ContinuousOn f (ball 0 1)) : LinfBound (ball 0 1) N f :=
  ⟨hf.aestronglyMeasurable measurableSet_ball,
    (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall h)⟩

lemma LinfBound.nonneg {f : E d → ℝ} {N : ℝ} (h : LinfBound (ball 0 1) N f) : 0 ≤ N := by
  have h0 : (volume.restrict (ball (0 : E d) 1)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact (measure_ball_pos _ _ one_pos).ne'
  have : (ae (volume.restrict (ball (0 : E d) 1))).NeBot := ae_neBot.2 h0
  obtain ⟨x, hx⟩ := h.2.exists
  exact (abs_nonneg _).trans hx

lemma gradient_congr {U : Set (E d)} (hU : IsOpen U) {v w : E d → ℝ} (h : EqOn v w U) {x : E d}
    (hx : x ∈ U) : gradient v x = gradient w x := by
  unfold gradient
  rw [(h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

lemma C1Bound.congr {U : Set (E d)} (hU : IsOpen U) {v w : E d → ℝ} {α C : ℝ} (hw : C1Bound U α C w)
    (h : EqOn v w U) : C1Bound U α C v := by
  refine ⟨hw.contDiffOn.congr h, fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [h hx]; exact hw.bound x hx
  · rw [gradient_congr hU h hx]; exact hw.bound_gradient x hx
  · rw [gradient_congr hU h hx, gradient_congr hU h hy]; exact hw.holder_gradient x hx y hy

/-- The weak gradient of a `C¹` function is its gradient. -/
lemma ae_gradient_eq {u w : E d → ℝ} {Du : E d → E d} (h : HasWeakGradient (ball 0 1) u Du)
    (hw : ContDiffOn ℝ 1 w (ball 0 1)) (huw : u =ᵐ[volume.restrict (ball 0 1)] w) :
    Du =ᵐ[volume.restrict (ball 0 1)] gradient w := by
  have hc : ∀ j, ContinuousOn (pd j w) (ball 0 1) := fun j =>
    (hw.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).clm_apply continuousOn_const
  have key : ∀ i, ∀ᵐ x, x ∈ ball (0 : E d) 1 → Du x i - pd i w x = 0 := by
    intro i
    have l1 : LocallyIntegrableOn (fun x => Du x i) (ball 0 1) := fun x hx => by
      obtain ⟨s, hs, hs'⟩ := h.2.1 x hx
      exact ⟨s, hs, (EuclideanSpace.proj i : E d →L[ℝ] ℝ).integrable_comp hs'⟩
    have l2 : LocallyIntegrableOn (pd i w) (ball 0 1) := (hc i).locallyIntegrableOn measurableSet_ball
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (l1.sub l2) fun φ h1 h2 h3 => ?_
    have hφ : IsTestFunction (ball 0 1) φ := ⟨h1, h2, h3⟩
    have e1 := h.2.2 φ hφ i
    have e2 := ibp_on isOpen_ball hw hφ i
    have e3 : ∫ x in ball 0 1, u x * pd i φ x = ∫ x in ball 0 1, w x * pd i φ x :=
      integral_congr_ae (huw.mono fun x hx => by simp only [hx])
    rw [← setIntegral_eq_of_test (U := ball (0 : E d) 1) fun x hx => by
      rw [hφ.zero_of_notMem hx, zero_smul]]
    have e4 : ∫ x in ball 0 1, φ x • (Du x i - pd i w x)
        = (∫ x in ball 0 1, Du x i * φ x) - ∫ x in ball 0 1, pd i w x * φ x := by
      rw [← integral_sub (integrableOn_mul_test l1 hφ) (integrableOn_mul_test l2 hφ)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)
    refine Eq.trans e4 ?_
    linarith
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [ae_all_iff.2 key] with x hx hxb
  ext i
  rw [gradient_apply]; linarith [hx i hxb]

section

variable {p₀ β C : ℝ} (hG : ∀ (p : ℝ) (f u : E d → ℝ) (Du : E d → E d), 2 < p → p < p₀ →
  IsWeakSolution p f u Du → LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) 1 f →
  ∃ w : E d → ℝ, u =ᵐ[volume.restrict (ball 0 (1 / 2))] w ∧ C1Bound (ball 0 (1 / 2)) β C w)

include hG

lemma local_rep {p : ℝ} (hp : 2 < p) (hp0 : p < p₀) {f u : E d → ℝ} {Du : E d → E d} {M N : ℝ}
    (h : IsWeakSolution p f u Du) (hu : LinfBound (ball 0 1) M u) (hf : LinfBound (ball 0 1) N f)
    {x : E d} (hx : x ∈ ball (0 : E d) 1) :
    ∃ (W : E d → ℝ) (s : ℝ), 0 < s ∧ ball x s ⊆ ball 0 1 ∧ ContDiffOn ℝ 1 W (ball x s) ∧
      u =ᵐ[volume.restrict (ball x s)] W := by
  have hM := hu.nonneg
  have hN := hf.nonneg
  obtain ⟨r, hr, hsub⟩ : ∃ r, 0 < r ∧ ball x r ⊆ ball 0 1 := Metric.isOpen_iff.1 isOpen_ball x hx
  wlog hr1 : r ≤ 1 generalizing r
  · exact this 1 one_pos ((ball_subset_ball (le_of_not_ge hr1)).trans hsub) le_rfl
  set A := M + N + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have h1 := h.rescale hp hr hsub hA0 0
  have b1 : LinfBound (ball 0 1) 1 fun y => A⁻¹ * (u (x + r • y) - 0) := by
    simp only [sub_zero]
    refine (hu.aff hr hsub (inv_nonneg.2 hA0.le)).mono ?_
    rw [inv_mul_le_iff₀ hA0]; linarith
  have b2 : LinfBound (ball 0 1) 1 fun y => r ^ p / A ^ (p - 1) * f (x + r • y) := by
    refine (hf.aff hr hsub (by positivity)).mono ?_
    have a1 : r ^ p ≤ 1 := Real.rpow_le_one hr.le hr1 (by linarith)
    have a2 : A ≤ A ^ (p - 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : 1 ≤ p - 1)
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    calc r ^ p * N ≤ 1 * N := by gcongr
      _ ≤ A ^ (p - 1) := by linarith
  obtain ⟨w, hw1, hw2⟩ := hG p _ _ _ hp hp0 h1 b1 b2
  have hmap : ∀ z ∈ ball x (r / 2), r⁻¹ • (z - x) ∈ ball (0 : E d) (1 / 2) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]; linarith
  have hinv : ∀ z : E d, x + r • r⁻¹ • (z - x) = z := fun z => by simp [smul_smul, hr.ne']
  refine ⟨fun z => A * w (r⁻¹ • (z - x)), r / 2, by positivity,
    (ball_subset_ball (by linarith)).trans hsub,
    contDiffOn_const.mul (hw2.contDiffOn.comp (by fun_prop) hmap), ?_⟩
  have hq : QuasiMeasurePreserving (fun z : E d => r⁻¹ • (z - x))
      (volume.restrict (ball x (r / 2))) (volume.restrict (ball 0 (1 / 2))) := by
    have := quasiMeasurePreserving_affine (-(r⁻¹ • x)) (inv_pos.2 hr)
    have e : (fun z : E d => r⁻¹ • (z - x)) = fun z => -(r⁻¹ • x) + r⁻¹ • z := by
      funext z; rw [smul_sub]; abel
    rw [e]
    refine this.restrict fun z hz => ?_
    have := hmap z hz
    rw [smul_sub] at this
    change -(r⁻¹ • x) + r⁻¹ • z ∈ _
    rwa [neg_add_eq_sub]
  filter_upwards [hq.ae hw1] with z hz
  rw [hinv, sub_zero] at hz
  rw [← hz, mul_inv_cancel_left₀ hA0.ne']

/-- Bounded weak solutions have a representative of class `C¹(B₁)`. -/
lemma exists_representative {p : ℝ} (hp : 2 < p) (hp0 : p < p₀) {f u : E d → ℝ} {Du : E d → E d}
    {M N : ℝ} (h : IsWeakSolution p f u Du) (hu : LinfBound (ball 0 1) M u)
    (hf : LinfBound (ball 0 1) N f) :
    ∃ w, u =ᵐ[volume.restrict (ball 0 1)] w ∧ IsC1Solution p f w := by
  classical
  choose! W s hs hsub hW hae using fun x (hx : x ∈ ball (0 : E d) 1) => local_rep hG hp hp0 h hu hf hx
  set w : E d → ℝ := fun z => W z z with hw
  have key : ∀ x ∈ ball (0 : E d) 1, EqOn w (W x) (ball x (s x)) := by
    intro x hx z hz
    have hz1 := hsub x hx hz
    have ho : IsOpen (ball z (s z) ∩ ball x (s x)) := isOpen_ball.inter isOpen_ball
    have e1 : W z =ᵐ[volume.restrict (ball z (s z) ∩ ball x (s x))] W x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae z hz1),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae x hx)] with y h1 h2
      rw [← h1, h2]
    exact Measure.eqOn_open_of_ae_eq e1 ho ((hW z hz1).continuousOn.mono inter_subset_left)
      ((hW x hx).continuousOn.mono inter_subset_right) ⟨mem_ball_self (hs z hz1), hz⟩
  have hw1 : ContDiffOn ℝ 1 w (ball 0 1) := fun x hx =>
    (((hW x hx).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hs x hx)))).congr_of_eventuallyEq
      ((key x hx).eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (hs x hx))))).contDiffWithinAt
  have hw2 : u =ᵐ[volume.restrict (ball 0 1)] w := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    have h1 := hae x hx.1
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff] at h1
    refine ⟨_, inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self (hs x hx.1))),
      measure_mono_null (fun z hz => ?_) h1⟩
    have h2 := hz.1
    simp only [mem_ofPred_eq, Classical.not_imp] at h2 ⊢
    exact ⟨hz.2, by rw [← key x hx.1 hz.2]; exact h2.2⟩
  exact ⟨w, hw2, hw1, h.congr EventuallyEq.rfl hw2 (ae_gradient_eq h.weakGradient hw1 hw2) hp⟩

lemma estimate_half {p : ℝ} (hp : 2 < p) (hp0 : p < p₀) {f u : E d → ℝ} (h : IsC1Solution p f u)
    (hu : LinfBound (ball 0 1) 1 u) (hf : LinfBound (ball 0 1) 1 f) : C1Bound (ball 0 (1 / 2)) β C u := by
  obtain ⟨w, hw1, hw2⟩ := hG p f u _ hp hp0 h.weak hu hf
  exact hw2.congr isOpen_ball (Measure.eqOn_open_of_ae_eq hw1 isOpen_ball
    (h.contDiffOn.continuousOn.mono (ball_subset_ball (by norm_num))) hw2.contDiffOn.continuousOn)

end

/-- Interior estimates in `B_{19/20}`. -/
lemma interior_estimate (hG : GradientEstimate d) : ∃ p₀ β C : ℝ, 2 < p₀ ∧ p₀ ≤ 3 ∧ 0 < β ∧ β < 1 ∧ 1 ≤ C ∧
    (∀ (p : ℝ) (f u : E d → ℝ), 2 < p → p < p₀ → IsC1Solution p f u → LinfBound (ball 0 1) 1 u →
      LinfBound (ball 0 1) 1 f → C1Bound (ball 0 (19 / 20)) β C u) ∧
    ∀ (p : ℝ) (f u : E d → ℝ) (Du : E d → E d) (M N : ℝ), 2 < p → p < p₀ → IsWeakSolution p f u Du →
      LinfBound (ball 0 1) M u → LinfBound (ball 0 1) N f →
      ∃ w, u =ᵐ[volume.restrict (ball 0 1)] w ∧ IsC1Solution p f w := by
  obtain ⟨p₀, β, C, hp₀, hβ, hβ1, hC, hG⟩ := hG
  refine ⟨min p₀ 3, β, 1600 * C + 1, lt_min hp₀ (by norm_num), min_le_right _ _, hβ, hβ1, by linarith,
    fun p f u hp hp0 h hu hf => ?_, fun p f u Du M N hp hp0 h hu hf =>
      exists_representative hG hp (hp0.trans_le (min_le_left _ _)) h hu hf⟩
  have hp0' := hp0.trans_le (min_le_left _ _)
  have hsub : ∀ x ∈ ball (0 : E d) (19 / 20), ball x (1 / 20) ⊆ ball (0 : E d) 1 := fun x hx z hz => by
    rw [mem_ball_zero_iff] at *
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_sub_norm_le z x
    linarith
  have hs1 : ball (0 : E d) (19 / 20) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have loc : ∀ x ∈ ball (0 : E d) (19 / 20), ∀ y ∈ ball (0 : E d) (1 / 2),
      ‖gradient u (x + (1 / 20 : ℝ) • y)‖ ≤ 20 * C ∧
      ‖gradient u (x + (1 / 20 : ℝ) • y) - gradient u x‖ ≤ 20 * C * ‖y‖ ^ β := by
    intro x hx
    have h1 := h.rescale hp (by norm_num : (0 : ℝ) < 1 / 20) (hsub x hx) one_pos 0
    have b1 : LinfBound (ball 0 1) 1 fun y => (1 : ℝ)⁻¹ * (u (x + (1 / 20 : ℝ) • y) - 0) := by
      simp only [sub_zero]
      exact (hu.aff (by norm_num) (hsub x hx) (by norm_num)).mono (by norm_num)
    have b2 : LinfBound (ball 0 1) 1 fun y =>
        (1 / 20 : ℝ) ^ p / 1 ^ (p - 1) * f (x + (1 / 20 : ℝ) • y) := by
      refine (hf.aff (by norm_num) (hsub x hx) (by positivity)).mono ?_
      rw [Real.one_rpow, div_one, mul_one]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have h2 := estimate_half hG hp hp0' h1 b1 b2
    have gr : ∀ y ∈ ball (0 : E d) (1 / 2), gradient u (x + (1 / 20 : ℝ) • y)
        = (20 : ℝ) • gradient (fun y => (1 : ℝ)⁻¹ * (u (x + (1 / 20 : ℝ) • y) - 0)) y := fun y hy => by
      rw [gradient_aff ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hsub x hx (mem_ball_affine
        (by norm_num) (ball_subset_ball (by norm_num) hy))))).differentiableAt (by simp)), smul_smul]
      norm_num
    have h0 : (0 : E d) ∈ ball (0 : E d) (1 / 2) := mem_ball_self (by norm_num)
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [gr y hy, norm_smul, Real.norm_of_nonneg (by norm_num)]
      gcongr; exact h2.bound_gradient y hy
    · have g0 := gr 0 h0
      rw [smul_zero, add_zero] at g0
      rw [gr y hy, g0, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num), mul_assoc]
      gcongr
      simpa using h2.holder_gradient y hy 0 h0
  have bg : ∀ x ∈ ball (0 : E d) (19 / 20), ‖gradient u x‖ ≤ 20 * C := fun x hx => by
    simpa using (loc x hx 0 (mem_ball_self (by norm_num))).1
  refine ⟨h.contDiffOn.mono hs1, fun x hx => ?_, fun x hx => (bg x hx).trans (by linarith),
    fun x hx y hy => ?_⟩
  · linarith [hu.pointwise h.contDiffOn.continuousOn x (hs1 hx)]
  · have h40 : (40 * ‖x - y‖) ^ β ≤ 40 * ‖x - y‖ ^ β := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 40) hβ1.le
    have h0 : 0 ≤ ‖x - y‖ ^ β := by positivity
    rcases lt_or_ge ‖x - y‖ (1 / 40) with hxy | hxy
    · have h1 := (loc y hy ((20 : ℝ) • (x - y)) (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)).2
      have e : y + (1 / 20 : ℝ) • (20 : ℝ) • (x - y) = x := by rw [smul_smul]; norm_num
      rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
      have h2 : (20 * ‖x - y‖) ^ β ≤ (40 * ‖x - y‖) ^ β := by gcongr; norm_num
      calc _ ≤ 20 * C * (20 * ‖x - y‖) ^ β := h1
        _ ≤ 20 * C * (40 * ‖x - y‖ ^ β) := by gcongr; exact h2.trans h40
        _ ≤ _ := by nlinarith
    · have h1 : 1 ≤ (40 * ‖x - y‖) ^ β := Real.one_le_rpow (by linarith) hβ.le
      calc _ ≤ ‖gradient u x‖ + ‖gradient u y‖ := norm_sub_le _ _
        _ ≤ 40 * C * 1 := by linarith [bg x hx, bg y hy]
        _ ≤ 40 * C * (40 * ‖x - y‖ ^ β) := by gcongr; exact h1.trans h40
        _ ≤ _ := by nlinarith

end PimentelRampassoSantos
