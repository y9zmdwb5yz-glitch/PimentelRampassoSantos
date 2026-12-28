module

public import PimentelRampassoSantos.Harmonic

@[expose] public section

/-!
# Tools: gradients, integration by parts, and the vector field `|ξ|^{p-2} ξ`

Adapted from the project `PimentelUrbano`; see `Poisson.lean`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

lemma gradient_apply (φ : E d → ℝ) (x : E d) (i : Fin d) : gradient φ x i = pd i φ x := by
  have h : inner ℝ (gradient φ x) (EuclideanSpace.single i (1 : ℝ)) = pd i φ x := by
    unfold gradient pd; exact InnerProductSpace.toDual_symm_apply
  rw [← h, EuclideanSpace.inner_single_right]; simp

lemma inner_eq_sum (x y : E d) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

lemma continuous_gradient {φ : E d → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hφ.continuous_fderiv (by simp))

lemma setIntegral_eq_of_test {U : Set (E d)} {g : E d → ℝ} (h : ∀ x ∉ U, g x = 0) :
    ∫ x in U, g x = ∫ x, g x := setIntegral_eq_integral_of_forall_compl_eq_zero h

lemma IsTestFunction.zero_of_notMem {U : Set (E d)} {φ : E d → ℝ} (h : IsTestFunction U φ) {x : E d}
    (hx : x ∉ U) : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (h.support h')

lemma IsTestFunction.univ {U : Set (E d)} {φ : E d → ℝ} (h : IsTestFunction U φ) :
    IsTestFunction Set.univ φ := ⟨h.smooth, h.compact, subset_univ _⟩

lemma ibp {f φ : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hφ : IsTestFunction univ φ) (i : Fin d) :
    ∫ x, f x * pd i φ x = - ∫ x, pd i f x * φ x := by
  have h1 := hf.continuous
  have h2 := (contDiff_pd hf i).continuous
  have h3 := hφ.smooth.continuous
  have h4 := (hφ.pd i).smooth.continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := f) (g := φ)
    (v := EuclideanSpace.single i (1 : ℝ))
    ((h2.mul h3).integrable_of_hasCompactSupport hφ.compact.mul_left)
    ((h1.mul h4).integrable_of_hasCompactSupport (hφ.pd i).compact.mul_left)
    ((h1.mul h3).integrable_of_hasCompactSupport hφ.compact.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.smooth.differentiable (by simp) x)

lemma quasiMeasurePreserving_affine (x₀ : E d) {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (fun x : E d => x₀ + r • x) := by
  have h1 : QuasiMeasurePreserving (fun x : E d => r • x) := by
    refine ⟨(measurable_const_smul r).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul _ hr.ne']
    exact Measure.smul_absolutelyContinuous
  exact (measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp h1

lemma mem_ball_affine {x₀ x : E d} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball (0 : E d) 1) :
    x₀ + r • x ∈ ball x₀ r := by
  rw [mem_ball_zero_iff] at hx
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith

lemma integrableOn_mul_test {U : Set (E d)} {g φ : E d → ℝ} (hg : LocallyIntegrableOn g U)
    (hφ : IsTestFunction U φ) : IntegrableOn (fun x => g x * φ x) U := by
  obtain ⟨C, _, hC⟩ := exists_bound hφ.smooth.continuous hφ.compact
  have h1 : IntegrableOn g (tsupport φ) := hg.integrableOn_compact_subset hφ.support hφ.compact
  have h2 : IntegrableOn (fun x => g x * φ x) (tsupport φ) :=
    IntegrableOn.mul_cont h1 hφ.smooth.continuous hC
  refine Integrable.integrableOn ?_
  rwa [integrableOn_iff_integrable_of_support_subset] at h2
  intro x hx
  by_contra h
  exact hx (by simp [image_eq_zero_of_notMem_tsupport h])

/-- `A_p(ξ) = |ξ|^{p-2} ξ`. -/
noncomputable def Ap (p : ℝ) (ξ : E d) : E d := ‖ξ‖ ^ (p - 2) • ξ

lemma rpow_mul_self {a p : ℝ} (ha : 0 ≤ a) (hp : 1 < p) : a ^ (p - 2) * a = a ^ (p - 1) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [mul_zero, Real.zero_rpow (by linarith)]
  · nth_rewrite 2 [← Real.rpow_one a]
    rw [← Real.rpow_add ha]; congr 1; ring

lemma norm_Ap {p : ℝ} (hp : 1 < p) (ξ : E d) : ‖Ap p ξ‖ = ‖ξ‖ ^ (p - 1) := by
  rw [Ap, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    rpow_mul_self (norm_nonneg _) hp]

lemma continuousAt_Ap {p : ℝ} (hp : 1 < p) (ξ : E d) :
    ContinuousAt (fun q : ℝ × E d => Ap q.1 q.2) (p, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h0 : Ap p (0 : E d) = 0 := by simp [Ap]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ContinuousAt (fun q : ℝ × E d => ‖q.2‖ ^ (q.1 - 1)) (p, 0) :=
      ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inr (by simp; linarith))
    have h2 := h1.tendsto
    simp only [norm_zero] at h2
    rw [Real.zero_rpow (by linarith)] at h2
    refine h2.congr' ?_
    have : ∀ᶠ q : ℝ × E d in 𝓝 (p, 0), 1 < q.1 := continuousAt_fst.eventually (lt_mem_nhds hp)
    filter_upwards [this] with q hq using (norm_Ap hq _).symm
  · unfold Ap
    have h1 : ContinuousAt (fun q : ℝ × E d => ‖q.2‖) (p, ξ) := continuousAt_snd.norm
    have h2 : ContinuousAt (fun q : ℝ × E d => q.1 - 2) (p, ξ) := continuousAt_fst.sub continuousAt_const
    exact ContinuousAt.smul (h1.rpow h2 (Or.inl (norm_ne_zero_iff.2 hξ))) continuousAt_snd

/-- Powers with bounded variable exponents of bounded functions. -/
lemma rpow_le_of_bdd {t C p P : ℝ} (ht : 0 ≤ t) (htC : t ≤ C) (hp : 0 ≤ p) (hP : p ≤ P) :
    t ^ p ≤ (max 1 C) ^ P := by
  calc t ^ p ≤ (max 1 C) ^ p := Real.rpow_le_rpow ht (htC.trans (le_max_right _ _)) hp
    _ ≤ (max 1 C) ^ P := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hP

lemma continuousOn_gradient {U : Set (E d)} (hU : IsOpen U) {v : E d → ℝ} (h : ContDiffOn ℝ 1 v U) :
    ContinuousOn (gradient v) U := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp_continuousOn
    (h.continuousOn_fderiv_of_isOpen hU (by simp))

lemma norm_Ap_le {p P C : ℝ} (hp : 1 < p) (hP : p ≤ P) {ξ : E d} (h : ‖ξ‖ ≤ C) :
    ‖Ap p ξ‖ ≤ (max 1 C) ^ P := by
  rw [norm_Ap hp]; exact rpow_le_of_bdd (norm_nonneg _) h (by linarith) (by linarith)

lemma exists_gradient_bound {U : Set (E d)} {φ : E d → ℝ} (hφ : IsTestFunction U φ) :
    ∃ C, ∀ x, ‖gradient φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hφ.smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφ.compact.fderiv ℝ)
  exact ⟨C, fun x => by unfold gradient; rw [LinearIsometryEquiv.norm_map]; exact hC x⟩

lemma gradient_sub_of {U : Set (E d)} (hU : IsOpen U) {v w : E d → ℝ} (hv : ContDiffOn ℝ 1 v U)
    (hw : ContDiffOn ℝ 1 w U) {x : E d} (hx : x ∈ U) :
    gradient (fun y => v y - w y) x = gradient v x - gradient w x := by
  have h1 := ((hv.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  unfold gradient
  rw [(h1.fun_sub h2).fderiv, map_sub]

/-- Integration by parts for a `C¹(U)` function and a test function. -/
lemma ibp_on {U : Set (E d)} (hU : IsOpen U) {z ψ : E d → ℝ} (hz : ContDiffOn ℝ 1 z U)
    (hψ : IsTestFunction U ψ) (i : Fin d) :
    ∫ x in U, z x * pd i ψ x = - ∫ x in U, pd i z x * ψ x := by
  have hz' : ContinuousOn (pd i z) U :=
    (hz.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have key : ∀ {g φ : E d → ℝ}, ContinuousOn g U → IsTestFunction U φ →
      Integrable (fun x => g x * φ x) := by
    intro g φ hg hφ
    refine (integrableOn_iff_integrable_of_support_subset ?_).1
      (integrableOn_mul_test (hg.locallyIntegrableOn hU.measurableSet) hφ)
    intro x hx
    by_contra h
    exact hx (by simp [hφ.zero_of_notMem h])
  rw [setIntegral_eq_of_test fun x hx => by rw [(hψ.pd i).zero_of_notMem hx, mul_zero],
    setIntegral_eq_of_test fun x hx => by rw [hψ.zero_of_notMem hx, mul_zero]]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := z) (g := ψ)
    (v := EuclideanSpace.single i (1 : ℝ)) (key hz' hψ) (key hz.continuousOn (hψ.pd i))
    (key hz.continuousOn hψ)
    (fun x hx => (hz.contDiffAt (hU.mem_nhds (hψ.support hx))).differentiableAt (by simp))
    (fun x _ => hψ.smooth.differentiable (by simp) x)

lemma continuousOn_Ap {U : Set (E d)} {p : E d → ℝ} {G : E d → E d} (hp : ContinuousOn p U)
    (hG : ContinuousOn G U) (h1 : ∀ x ∈ U, 1 < p x) : ContinuousOn (fun x => Ap (p x) (G x)) U :=
  fun x hx => (continuousAt_Ap (h1 x hx) (G x)).comp_continuousWithinAt
    (f := fun x => (p x, G x)) ((hp x hx).prodMk (hG x hx))

end PimentelRampassoSantos
