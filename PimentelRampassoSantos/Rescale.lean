module

public import PimentelRampassoSantos.Compactness

@[expose] public section

/-!
# Scaling

If `u` solves the equation in `B₁` and `B_r(x₀) ⊆ B₁`, then `v(y) = (u(x₀ + r y) - c)/A` solves the equation in
`B₁` with source `r^p A^{1-p} f(x₀ + r y)`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

lemma IsWeakSolution.congr {p : ℝ} {f g u v : E d → ℝ} {Du Dv : E d → E d} (h : IsWeakSolution p f u Du)
    (h1 : f =ᵐ[volume.restrict (ball 0 1)] g) (h2 : u =ᵐ[volume.restrict (ball 0 1)] v)
    (h3 : Du =ᵐ[volume.restrict (ball 0 1)] Dv) (hp : 2 < p) : IsWeakSolution p g v Dv := by
  have m1 := h.memLp.ae_eq h2
  have m2 := h.memLp_gradient.ae_eq h3
  have hf : IsFiniteMeasure (volume.restrict (ball (0 : E d) 1)) := ⟨by simp [measure_ball_lt_top]⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨m1, m2, ⟨IntegrableOn.locallyIntegrableOn (m1.integrable hp1),
    IntegrableOn.locallyIntegrableOn (m2.integrable hp1), fun φ hφ i => ?_⟩, fun φ hφ => ?_⟩
  · have := h.weakGradient.2.2 φ hφ i
    have e1 : ∫ x in ball 0 1, u x * pd i φ x = ∫ x in ball 0 1, v x * pd i φ x :=
      integral_congr_ae (h2.mono fun x hx => by simp only [hx])
    have e2 : ∫ x in ball 0 1, Du x i * φ x = ∫ x in ball 0 1, Dv x i * φ x :=
      integral_congr_ae (h3.mono fun x hx => by simp only [hx])
    rwa [e1, e2] at this
  · have := h.eq φ hφ
    have e1 : ∫ x in ball 0 1, inner ℝ (‖Du x‖ ^ (p - 2) • Du x) (gradient φ x)
        = ∫ x in ball 0 1, inner ℝ (‖Dv x‖ ^ (p - 2) • Dv x) (gradient φ x) :=
      integral_congr_ae (h3.mono fun x hx => by simp only [hx])
    have e2 : ∫ x in ball 0 1, f x * φ x = ∫ x in ball 0 1, g x * φ x :=
      integral_congr_ae (h1.mono fun x hx => by simp only [hx])
    rwa [e1, e2] at this

section

variable {x₀ : E d} {r : ℝ}

/-- Change of variables. -/
lemma setIntegral_aff (hr : 0 < r) (hsub : ball x₀ r ⊆ ball (0 : E d) 1) {G : E d → ℝ}
    (hG : ∀ x ∉ ball (0 : E d) 1, G x = 0) :
    ∫ y in ball 0 1, G y = (r ^ d)⁻¹ * ∫ x in ball 0 1, G (r⁻¹ • (x - x₀)) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hG,
    setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_const_mul, integral_rescale G x₀ hr]
  intro x hx
  refine hG _ fun h => hx (hsub ?_)
  have := mem_ball_affine (x₀ := x₀) hr h
  simpa [smul_smul, hr.ne'] using this

lemma isTestFunction_aff (hr : 0 < r) (hsub : ball x₀ r ⊆ ball (0 : E d) 1) {φ : E d → ℝ}
    (hφ : IsTestFunction (ball 0 1) φ) : IsTestFunction (ball 0 1) fun x => φ (r⁻¹ • (x - x₀)) := by
  refine ⟨hφ.smooth.comp (by fun_prop), ?_, ?_⟩
  · refine HasCompactSupport.intro (hφ.compact.image (f := fun x : E d => x₀ + r • x) (by fun_prop))
      fun x hx => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, ?_⟩
    simp [smul_smul, hr.ne']
  · have h1 : tsupport (fun x => φ (r⁻¹ • (x - x₀))) ⊆ (fun x => r⁻¹ • (x - x₀)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ (by fun_prop)
    intro x hx
    have h2 := hsub (mem_ball_affine (x₀ := x₀) hr (hφ.support (h1 hx)))
    simpa [smul_smul, hr.ne'] using h2

lemma gradient_aff_test {φ : E d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : E d) :
    gradient (fun x => φ (r⁻¹ • (x - x₀))) x = r⁻¹ • gradient φ (r⁻¹ • (x - x₀)) := by
  ext i
  rw [gradient_apply, pd_comp_affine (hφ.differentiable (by simp))]
  simp [gradient_apply]

lemma memLp_aff {F : Type*} [NormedAddCommGroup F] (hr : 0 < r) (hsub : ball x₀ r ⊆ ball (0 : E d) 1)
    {q : ℝ≥0∞} {g : E d → F} (hg : MemLp g q (volume.restrict (ball 0 1))) :
    MemLp (fun y => g (x₀ + r • y)) q (volume.restrict (ball 0 1)) := by
  have hm : Measurable fun y : E d => x₀ + r • y := by fun_prop
  refine MemLp.comp_of_map (g := g) (f := fun y : E d => x₀ + r • y) ?_ hm.aemeasurable
  refine (hg.smul_measure (c := ENNReal.ofReal |(r ^ Module.finrank ℝ (E d))⁻¹|) ENNReal.ofReal_ne_top).mono_measure ?_
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), smul_apply,
    Measure.restrict_apply hs, smul_eq_mul]
  calc volume ((fun y : E d => x₀ + r • y) ⁻¹' s ∩ ball 0 1)
      ≤ volume ((fun y : E d => r • y) ⁻¹' ((fun y => x₀ + y) ⁻¹' (s ∩ ball 0 1))) := by
        refine measure_mono fun y hy => ?_
        exact ⟨hy.1, hsub (mem_ball_affine hr hy.2)⟩
    _ = _ := by
        rw [Measure.addHaar_preimage_smul _ hr.ne', measure_preimage_add]

lemma quasi_aff (hr : 0 < r) (hsub : ball x₀ r ⊆ ball (0 : E d) 1) :
    QuasiMeasurePreserving (fun x : E d => x₀ + r • x)
      (volume.restrict (ball 0 1)) (volume.restrict (ball 0 1)) :=
  (quasiMeasurePreserving_affine x₀ hr).restrict fun _ hx => hsub (mem_ball_affine hr hx)

lemma LinfBound.aff (hr : 0 < r) (hsub : ball x₀ r ⊆ ball (0 : E d) 1) {f : E d → ℝ} {N : ℝ}
    (hf : LinfBound (ball 0 1) N f) {K : ℝ} (hK : 0 ≤ K) :
    LinfBound (ball 0 1) (K * N) fun y => K * f (x₀ + r • y) := by
  refine ⟨(hf.1.comp_quasiMeasurePreserving (quasi_aff hr hsub)).const_mul K, ?_⟩
  filter_upwards [(quasi_aff hr hsub).ae hf.2] with x hx
  rw [abs_mul, abs_of_nonneg hK]; gcongr

lemma LinfBound.mono {U : Set (E d)} {f : E d → ℝ} {N N' : ℝ} (h : LinfBound U N f) (hN : N ≤ N') :
    LinfBound U N' f := ⟨h.1, h.2.mono fun _ hx => hx.trans hN⟩

lemma flux_smul {p t : ℝ} (ht : 0 < t) (ξ : E d) :
    ‖t • ξ‖ ^ (p - 2) • t • ξ = t ^ (p - 1) • ‖ξ‖ ^ (p - 2) • ξ := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg _), smul_smul, smul_smul]
  congr 1
  rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one ht.ne']; ring

/-- The scaling lemma. -/
lemma IsWeakSolution.rescale {p : ℝ} (hp : 2 < p) {f u : E d → ℝ} {Du : E d → E d}
    (h : IsWeakSolution p f u Du) (hr : 0 < r) (hsub : ball x₀ r ⊆ ball (0 : E d) 1) {A : ℝ} (hA : 0 < A)
    (c : ℝ) : IsWeakSolution p (fun y => r ^ p / A ^ (p - 1) * f (x₀ + r • y))
      (fun y => A⁻¹ * (u (x₀ + r • y) - c)) (fun y => (r / A) • Du (x₀ + r • y)) := by
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : E d) 1)) := ⟨by simp [measure_ball_lt_top]⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have m0 := memLp_aff hr hsub h.memLp
  have m1 : MemLp (fun y => A⁻¹ * (u (x₀ + r • y) - c)) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) := (m0.sub (memLp_const c)).const_mul _
  have m2 : MemLp (fun y => (r / A) • Du (x₀ + r • y)) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) := (memLp_aff hr hsub h.memLp_gradient).const_smul (r / A)
  have hinv : ∀ x : E d, x₀ + r • r⁻¹ • (x - x₀) = x := fun x => by simp [smul_smul, hr.ne']
  refine ⟨m1, m2, ⟨IntegrableOn.locallyIntegrableOn (m1.integrable hp1),
    IntegrableOn.locallyIntegrableOn (m2.integrable hp1), fun φ hφ i => ?_⟩, fun φ hφ => ?_⟩
  · have hψ := isTestFunction_aff hr hsub hφ
    have e1 := h.weakGradient.2.2 _ hψ i
    rw [pd_comp_affine (hφ.smooth.differentiable (by simp))] at e1
    have e2 := setIntegral_aff hr hsub (G := fun y => u (x₀ + r • y) * pd i φ y)
      fun x hx => by simp only [(hφ.pd i).zero_of_notMem hx, mul_zero]
    have e3 := setIntegral_aff hr hsub (G := fun y => Du (x₀ + r • y) i * φ y)
      fun x hx => by simp only [hφ.zero_of_notMem hx, mul_zero]
    simp only [hinv] at e2 e3
    have e4 : ∫ y in ball (0 : E d) 1, c * pd i φ y = 0 := by
      rw [integral_const_mul, setIntegral_eq_of_test fun x hx => (hφ.pd i).zero_of_notMem hx]
      have := ibp (f := fun _ => (1 : ℝ)) contDiff_const hφ.univ i
      simp only [one_mul] at this
      rw [this]; simp [pd]
    have e5 : ∫ x in ball (0 : E d) 1, u x * (r⁻¹ * pd i φ (r⁻¹ • (x - x₀)))
        = r⁻¹ * ∫ x in ball (0 : E d) 1, u x * pd i φ (r⁻¹ • (x - x₀)) := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e5] at e1
    have i1 : IntegrableOn (fun y => u (x₀ + r • y) * pd i φ y) (ball 0 1) :=
      integrableOn_mul_test (IntegrableOn.locallyIntegrableOn (m0.integrable hp1)) (hφ.pd i)
    have i2 : IntegrableOn (fun y => c * pd i φ y) (ball 0 1) :=
      (((hφ.pd i).smooth.continuous.integrable_of_hasCompactSupport (hφ.pd i).compact).const_mul c).integrableOn
    have e6 : ∫ y in ball (0 : E d) 1, A⁻¹ * (u (x₀ + r • y) - c) * pd i φ y
        = A⁻¹ * ((∫ y in ball (0 : E d) 1, u (x₀ + r • y) * pd i φ y)
          - ∫ y in ball (0 : E d) 1, c * pd i φ y) := by
      rw [← integral_sub i1 i2, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have e7 : ∫ y in ball (0 : E d) 1, ((r / A) • Du (x₀ + r • y)) i * φ y
        = r / A * ∫ y in ball (0 : E d) 1, Du (x₀ + r • y) i * φ y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp; ring)
    rw [e6, e4, e7, e2, e3]
    have e8 : ∫ x in ball (0 : E d) 1, u x * pd i φ (r⁻¹ • (x - x₀))
        = -(r * ∫ x in ball (0 : E d) 1, Du x i * φ (r⁻¹ • (x - x₀))) := by
      have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      linear_combination r * e1 - (∫ x in ball (0 : E d) 1, u x * pd i φ (r⁻¹ • (x - x₀))) * this
    rw [e8]; ring
  · have hψ := isTestFunction_aff hr hsub hφ
    have e1 := h.eq _ hψ
    have hg0 : ∀ x ∉ ball (0 : E d) 1, gradient φ x = 0 := fun x hx => by
      ext i; rw [gradient_apply, (hφ.pd i).zero_of_notMem hx]; rfl
    have e2 := setIntegral_aff hr hsub
      (G := fun y => inner ℝ (‖Du (x₀ + r • y)‖ ^ (p - 2) • Du (x₀ + r • y)) (gradient φ y))
      fun x hx => by simp only [hg0 x hx, inner_zero_right]
    have e3 := setIntegral_aff hr hsub (G := fun y => f (x₀ + r • y) * φ y)
      fun x hx => by simp only [hφ.zero_of_notMem hx, mul_zero]
    simp only [hinv] at e2 e3
    have e4 : ∫ x in ball (0 : E d) 1, inner ℝ (‖Du x‖ ^ (p - 2) • Du x)
          (gradient (fun x => φ (r⁻¹ • (x - x₀))) x)
        = r⁻¹ * ∫ x in ball (0 : E d) 1, inner ℝ (‖Du x‖ ^ (p - 2) • Du x) (gradient φ (r⁻¹ • (x - x₀))) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [gradient_aff_test hφ.smooth, real_inner_smul_right])
    rw [e4] at e1
    have e5 : ∫ y in ball (0 : E d) 1, inner ℝ (‖(r / A) • Du (x₀ + r • y)‖ ^ (p - 2) •
          (r / A) • Du (x₀ + r • y)) (gradient φ y)
        = (r / A) ^ (p - 1) * ∫ y in ball (0 : E d) 1,
          inner ℝ (‖Du (x₀ + r • y)‖ ^ (p - 2) • Du (x₀ + r • y)) (gradient φ y) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [flux_smul (div_pos hr hA)]; rw [real_inner_smul_left])
    have e6 : ∫ y in ball (0 : E d) 1, r ^ p / A ^ (p - 1) * f (x₀ + r • y) * φ y
        = r ^ p / A ^ (p - 1) * ∫ y in ball (0 : E d) 1, f (x₀ + r • y) * φ y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have e7 : r ^ p = r ^ (p - 1) * r := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    rw [e5, e6, e2, e3, Real.div_rpow hr.le hA.le, e7]
    have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    linear_combination (r ^ (p - 1) / A ^ (p - 1) * (r ^ d)⁻¹ * r) * e1 -
      (r ^ (p - 1) / A ^ (p - 1) * (r ^ d)⁻¹ * ∫ x in ball (0 : E d) 1,
        inner ℝ (‖Du x‖ ^ (p - 2) • Du x) (gradient φ (r⁻¹ • (x - x₀)))) * this

lemma gradient_aff {u : E d → ℝ} {y : E d} (hu : DifferentiableAt ℝ u (x₀ + r • y)) (A c : ℝ) :
    gradient (fun y => A⁻¹ * (u (x₀ + r • y) - c)) y = (r / A) • gradient u (x₀ + r • y) := by
  have h1 : HasFDerivAt (fun y : E d => x₀ + r • y) (r • ContinuousLinearMap.id ℝ (E d)) y :=
    ((hasFDerivAt_id y).const_smul r).const_add x₀
  have h2 := ((hu.hasFDerivAt.comp y h1).sub_const c).const_mul A⁻¹
  ext i
  rw [gradient_apply, pd, show (fun y => A⁻¹ * (u (x₀ + r • y) - c))
    = fun y => A⁻¹ * ((u ∘ fun y => x₀ + r • y) y - c) from rfl, h2.fderiv]
  simp [gradient_apply, pd]
  ring

lemma contDiffOn_aff (hr : 0 < r) (hsub : ball x₀ r ⊆ ball (0 : E d) 1) {u : E d → ℝ}
    (hu : ContDiffOn ℝ 1 u (ball 0 1)) (A c : ℝ) :
    ContDiffOn ℝ 1 (fun y => A⁻¹ * (u (x₀ + r • y) - c)) (ball 0 1) := by
  have : ContDiffOn ℝ 1 (fun y => u (x₀ + r • y)) (ball (0 : E d) 1) :=
    hu.comp (by fun_prop) fun _ hx => hsub (mem_ball_affine hr hx)
  exact contDiffOn_const.mul (this.sub contDiffOn_const)

lemma IsC1Solution.rescale {p : ℝ} (hp : 2 < p) {f u : E d → ℝ} (h : IsC1Solution p f u) (hr : 0 < r)
    (hsub : ball x₀ r ⊆ ball (0 : E d) 1) {A : ℝ} (hA : 0 < A) (c : ℝ) :
    IsC1Solution p (fun y => r ^ p / A ^ (p - 1) * f (x₀ + r • y))
      (fun y => A⁻¹ * (u (x₀ + r • y) - c)) := by
  refine ⟨contDiffOn_aff hr hsub h.contDiffOn A c, (h.weak.rescale hp hr hsub hA c).congr
    EventuallyEq.rfl EventuallyEq.rfl ?_ hp⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact (gradient_aff ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds
    (hsub (mem_ball_affine hr hy)))).differentiableAt (by simp)) A c).symm

end

end PimentelRampassoSantos
