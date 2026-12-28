module

public import PimentelRampassoSantos.Representative

@[expose] public section

/-!
# The dependence on `‖f‖` in Theorem 1

The equation is homogeneous under `u ↦ K u`, `f ↦ K^{p-1} f`. For this reason an estimate by
`C (‖u‖_∞ + ‖f‖_∞)` cannot hold with one constant for all solutions, for any fixed `p > 2`, and Theorem 1 is
stated with `‖f‖_∞^{1/(p-1)}`. This concerns only the form of the estimate, not the regularity
`u ∈ C^{1,α}(B_{1/2})`. The example is `u(x) = A sin(x₁/δ)` with `A^{p-2} = δ^p`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

lemma hasDerivAt_signed_rpow {e : ℝ} (he : 0 < e) (t : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ e * t) ((e + 1) * |t| ^ e) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 : HasDerivAt (fun t : ℝ => (-t) ^ e * t) ((-1 * e * (-t) ^ (e - 1)) * t + (-t) ^ e * 1) t :=
      ((hasDerivAt_neg t).rpow_const (Or.inl (by linarith))).mul (hasDerivAt_id t)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
    · rw [abs_of_neg ht]
      have : (-t) ^ e = (-t) ^ (e - 1) * (-t) := by
        rw [← Real.rpow_add_one (by linarith : -t ≠ 0), sub_add_cancel]
      rw [this]; ring
  · rw [abs_zero, Real.zero_rpow he.ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have h1 : Tendsto (fun s : ℝ => |s| ^ e) (𝓝[≠] 0) (𝓝 0) := by
      have : ContinuousAt (fun s : ℝ => |s| ^ e) 0 :=
        continuous_abs.continuousAt.rpow_const (Or.inr he.le)
      have h2 := this.tendsto
      simp only [abs_zero, Real.zero_rpow he.ne'] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    simp [slope_def_field, hs']
  · have h1 : HasDerivAt (fun t : ℝ => t ^ e * t) ((1 * e * t ^ (e - 1)) * t + t ^ e * 1) t :=
      ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).mul (hasDerivAt_id t)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    · rw [abs_of_pos ht]
      have : t ^ e = t ^ (e - 1) * t := by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
      rw [this]; ring

/-- For every `p > 2`, no constant `C` gives `|Du(0)| ≤ C (‖u‖_∞ + ‖f‖_∞)` for all solutions. In
particular the estimate printed in Theorem 1, and the one in Lemma 1 for `q = ∞`, need a different power of
`‖f‖_∞`. -/
theorem linear_bound_fails (hd : 1 ≤ d) {p : ℝ} (hp : 2 < p) :
    ¬ ∃ C : ℝ, ∀ (M N : ℝ) (f u : E d → ℝ), IsC1Solution p f u → LinfBound (ball 0 1) M u →
      LinfBound (ball 0 1) N f → ‖gradient u 0‖ ≤ C * (M + N) := by
  rintro ⟨C, hC⟩
  let j : Fin d := ⟨0, hd⟩
  have he : 0 < p - 2 := by linarith
  set δ : ℝ := (|C| * p + 1)⁻¹ with hδd
  have hpos : 0 < |C| * p + 1 := by positivity
  have hδ : 0 < δ := inv_pos.2 hpos
  set A : ℝ := δ ^ (p / (p - 2)) with hA
  have hA0 : 0 < A := by positivity
  have hAp : A ^ (p - 2) = δ ^ p := by
    rw [hA, ← Real.rpow_mul hδ.le, div_mul_cancel₀ _ he.ne']
  -- functions of `x₁`
  have hline : ∀ {g : ℝ → ℝ} {g' : ℝ} {x : E d}, HasDerivAt g g' (δ⁻¹ * x j) →
      HasFDerivAt (fun x : E d => g (δ⁻¹ * x j)) (g' • δ⁻¹ • (EuclideanSpace.proj j : E d →L[ℝ] ℝ)) x := by
    intro g g' x h
    have h1 : HasFDerivAt (fun x : E d => δ⁻¹ * x j) (δ⁻¹ • (EuclideanSpace.proj j : E d →L[ℝ] ℝ)) x :=
      ((EuclideanSpace.proj j : E d →L[ℝ] ℝ).hasFDerivAt).const_mul δ⁻¹
    exact h.comp_hasFDerivAt x h1
  set u : E d → ℝ := fun x => A * Real.sin (δ⁻¹ * x j) with hu
  have hus : ContDiff ℝ (⊤ : ℕ∞) u := by
    have : ContDiff ℝ (⊤ : ℕ∞) fun x : E d => δ⁻¹ * x j := by fun_prop
    exact contDiff_const.mul (Real.contDiff_sin.comp this)
  have hgu : ∀ x, gradient u x = (A * δ⁻¹ * Real.cos (δ⁻¹ * x j)) • EuclideanSpace.single j (1 : ℝ) := by
    intro x
    ext i
    have h1 := (hline (x := x) (Real.hasDerivAt_sin (δ⁻¹ * x j))).const_mul A
    rw [gradient_apply, pd_eq (f := u) h1]
    simp [PiLp.single_apply, eq_comm]
    ring_nf
  set B : ℝ := (A * δ⁻¹) ^ (p - 1) with hB
  have hB0 : 0 < B := by positivity
  set F : E d → ℝ := fun x => B * (|Real.cos (δ⁻¹ * x j)| ^ (p - 2) * Real.cos (δ⁻¹ * x j)) with hF
  set f : E d → ℝ := fun x => B * (((p - 2 + 1) * |Real.cos (δ⁻¹ * x j)| ^ (p - 2) *
    (-Real.sin (δ⁻¹ * x j))) * δ⁻¹) with hf
  have hFd : ∀ x, HasFDerivAt F (B • ((p - 2 + 1) * |Real.cos (δ⁻¹ * x j)| ^ (p - 2) *
      (-Real.sin (δ⁻¹ * x j))) • δ⁻¹ • (EuclideanSpace.proj j : E d →L[ℝ] ℝ)) x := fun x =>
    (hline (g := fun y => |Real.cos y| ^ (p - 2) * Real.cos y)
      ((hasDerivAt_signed_rpow he _).comp _ (Real.hasDerivAt_cos (δ⁻¹ * x j)))).const_mul B
  have hcabs : Continuous fun x : E d => |Real.cos (δ⁻¹ * x j)| ^ (p - 2) :=
    (by fun_prop : Continuous fun x : E d => |Real.cos (δ⁻¹ * x j)|).rpow_const fun _ => Or.inr he.le
  have hfc : Continuous f := by
    have h2 : Continuous fun x : E d => Real.sin (δ⁻¹ * x j) := by fun_prop
    exact continuous_const.mul (((continuous_const.mul hcabs).mul h2.neg).mul continuous_const)
  have hF1 : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hFd x).differentiableAt, ?_⟩
    rw [funext fun x => (hFd x).fderiv]
    have h2 : Continuous fun x : E d => Real.sin (δ⁻¹ * x j) := by fun_prop
    exact (((continuous_const.mul hcabs).mul h2.neg).smul continuous_const).const_smul B
  have hpF : ∀ x, pd j F x = f x := fun x => by
    rw [pd_eq (hFd x)]; simp [hf]
  have hflux : ∀ x, ‖gradient u x‖ ^ (p - 2) • gradient u x = F x • EuclideanSpace.single j (1 : ℝ) := by
    intro x
    have h0 : 0 < A * δ⁻¹ := by positivity
    rw [hgu x, norm_smul, smul_smul]
    congr 1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h0]
    simp only [PiLp.norm_single, norm_one, mul_one]
    rw [Real.mul_rpow h0.le (abs_nonneg _)]
    have : B = (A * δ⁻¹) ^ (p - 2) * (A * δ⁻¹) := by
      rw [hB, ← Real.rpow_add_one h0.ne']; congr 1; ring
    simp only [hF, this]; ring
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : E d) 1)) := ⟨by simp [measure_ball_lt_top]⟩
  have hub : ∀ x, |u x| ≤ A := fun x => by
    simp only [hu]
    rw [abs_mul, abs_of_pos hA0]
    exact mul_le_of_le_one_right hA0.le (Real.abs_sin_le_one _)
  have hgc : Continuous (gradient u) := continuous_gradient (hus.of_le (by simp))
  have hgb : ∀ x, ‖gradient u x‖ ≤ A * δ⁻¹ := fun x => by
    rw [hgu x, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < A * δ⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hsol : IsC1Solution p f u := by
    refine ⟨(hus.of_le (by simp)).contDiffOn, MemLp.of_bound hus.continuous.aestronglyMeasurable A
      (Eventually.of_forall hub), MemLp.of_bound hgc.aestronglyMeasurable (A * δ⁻¹)
      (Eventually.of_forall hgb), ⟨hus.continuous.locallyIntegrable.locallyIntegrableOn _,
      hgc.locallyIntegrable.locallyIntegrableOn _, fun φ hφ i => ?_⟩, fun φ hφ => ?_⟩
    · simp only [gradient_apply]
      exact ibp_on isOpen_ball (hus.of_le (by simp)).contDiffOn hφ i
    · have h1 := ibp_on isOpen_ball hF1.contDiffOn hφ j
      simp only [hpF] at h1
      have h2 : ∀ x, inner ℝ (‖gradient u x‖ ^ (p - 2) • gradient u x) (gradient φ x) = F x * pd j φ x :=
        fun x => by
          rw [hflux x, real_inner_smul_left, EuclideanSpace.inner_single_left, gradient_apply]; simp
      simp only [h2, h1]
      exact neg_add_cancel _
  have hBN : B * (p - 1) * δ⁻¹ = (p - 1) * A := by
    have h1 : B = A ^ (p - 2) * A * (δ ^ p)⁻¹ * δ := by
      rw [hB, Real.mul_rpow hA0.le (by positivity), Real.inv_rpow hδ.le]
      have e1 : A ^ (p - 1) = A ^ (p - 2) * A := by rw [← Real.rpow_add_one hA0.ne']; congr 1; ring
      have e2 : δ ^ p = δ ^ (p - 1) * δ := by rw [← Real.rpow_add_one hδ.ne', sub_add_cancel]
      rw [e1, e2]; field_simp
    have h2 : 0 < δ ^ p := by positivity
    rw [h1, hAp]; field_simp
  have hfb : ∀ x, |f x| ≤ (p - 1) * A := fun x => by
    rw [← hBN]
    simp only [hf]
    rw [abs_mul, abs_of_pos hB0, abs_mul, abs_of_pos (inv_pos.2 hδ), abs_mul, abs_neg, abs_mul,
      abs_of_pos (by linarith : 0 < p - 2 + 1), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have a1 : |Real.cos (δ⁻¹ * x j)| ^ (p - 2) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) he.le
    have a2 := Real.abs_sin_le_one (δ⁻¹ * x j)
    calc _ ≤ B * ((p - 2 + 1) * 1 * 1 * δ⁻¹) := by gcongr
      _ = _ := by ring
  have h := hC A ((p - 1) * A) f u hsol
    ⟨hus.continuous.aestronglyMeasurable, Eventually.of_forall hub⟩
    ⟨hfc.aestronglyMeasurable, Eventually.of_forall hfb⟩
  have h0 : ‖gradient u 0‖ = A * δ⁻¹ := by
    rw [hgu 0, norm_smul, PiLp.norm_single]; simp [abs_of_pos hA0, abs_of_pos hδ]
  rw [h0] at h
  have h3 : A * δ⁻¹ ≤ A * (|C| * p) := by
    calc _ ≤ C * (A + (p - 1) * A) := h
      _ = C * (p * A) := by ring
      _ ≤ |C| * (p * A) := by gcongr; exact le_abs_self C
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_left h3 hA0
  rw [hδd, inv_inv] at h4
  linarith

end PimentelRampassoSantos
