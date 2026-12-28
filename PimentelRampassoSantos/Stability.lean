module

public import PimentelRampassoSantos.Representative
public import PimentelRampassoSantos.Flux

@[expose] public section

/-!
# Proposition 1: sequential stability

The proof is the one in the paper: test the equation, and pass to the limit by dominated convergence.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

lemma Ap_two (ξ : E d) : Ap 2 ξ = ξ := by simp [Ap]

lemma stability_core {R B : ℝ} (hR1 : R ≤ 1) {p δ : ℕ → ℝ} {f v : ℕ → E d → ℝ} {v₀ : E d → ℝ}
    (hp : ∀ n, 2 < p n) (hp2 : Tendsto p atTop (𝓝 2)) (hv : ∀ n, IsC1Solution (p n) (f n) (v n))
    (hB : ∀ᶠ n in atTop, ∀ x ∈ ball (0 : E d) R, ‖gradient (v n) x‖ ≤ B)
    (hlim : ∀ x ∈ ball (0 : E d) R, Tendsto (fun n => gradient (v n) x) atTop (𝓝 (gradient v₀ x)))
    (hf : ∀ n, LinfBound (ball 0 1) (δ n) (f n)) (hδ : Tendsto δ atTop (𝓝 0)) (φ : E d → ℝ)
    (hφ : IsTestFunction (ball 0 R) φ) : ∫ x in ball 0 R, inner ℝ (gradient v₀ x) (gradient φ x) = 0 := by
  have hsub : ball (0 : E d) R ⊆ ball 0 1 := ball_subset_ball hR1
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : E d) R)) := ⟨by simp [measure_ball_lt_top]⟩
  obtain ⟨C', hC'⟩ := exists_gradient_bound hφ
  have hφ1 : IsTestFunction (ball 0 1) φ := ⟨hφ.smooth, hφ.compact, hφ.support.trans hsub⟩
  have hg0 : ∀ x ∉ ball (0 : E d) R, gradient φ x = 0 := fun x hx => by
    ext i; rw [gradient_apply, (hφ.pd i).zero_of_notMem hx]; rfl
  have h1 : Tendsto (fun n => ∫ x in ball 0 R, inner ℝ (Ap (p n) (gradient (v n) x)) (gradient φ x)) atTop
      (𝓝 (∫ x in ball 0 R, inner ℝ (gradient v₀ x) (gradient φ x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (max 1 B) ^ (3 : ℝ) * C')
      (Eventually.of_forall fun n => ?_) ?_ (integrable_const _) ?_
    · exact ((continuousOn_Ap (p := fun _ => p n) continuousOn_const (continuousOn_gradient isOpen_ball
        ((hv n).contDiffOn.mono hsub)) fun x _ => by linarith [hp n]).aestronglyMeasurable
        measurableSet_ball).inner
        (continuous_gradient (hφ.smooth.of_le (by simp))).aestronglyMeasurable
    · filter_upwards [hB, hp2.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < 3))] with n hn hn3
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_mul (norm_Ap_le (by linarith [hp n]) hn3.le (hn x hx)) (hC' x) (norm_nonneg _)
        (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have h1 := (continuousAt_Ap (by norm_num : (1 : ℝ) < 2) (gradient v₀ x)).tendsto.comp
        (hp2.prodMk_nhds (hlim x hx))
      rw [Ap_two] at h1
      exact h1.inner tendsto_const_nhds
  have h2 : ∀ n, ∫ x in ball 0 R, inner ℝ (Ap (p n) (gradient (v n) x)) (gradient φ x)
      = -∫ x in ball 0 1, f n x * φ x := fun n => by
    have h3 := (hv n).weak.eq φ hφ1
    rw [setIntegral_eq_of_test fun x hx => by rw [hg0 x hx, inner_zero_right]]
    rw [setIntegral_eq_of_test fun x hx => by rw [hg0 x fun h => hx (hsub h), inner_zero_right]] at h3
    exact eq_neg_of_add_eq_zero_left h3
  have h3 : Tendsto (fun n => -∫ x in ball 0 1, f n x * φ x) atTop (𝓝 0) := by
    have i1 : Integrable fun x => |φ x| :=
      (hφ.smooth.continuous.integrable_of_hasCompactSupport hφ.compact).abs
    have h4 : Tendsto (fun n => δ n * ∫ x in ball (0 : E d) 1, |φ x|) atTop (𝓝 0) := by
      simpa using hδ.mul_const (∫ x in ball (0 : E d) 1, |φ x|)
    refine squeeze_zero_norm (fun n => ?_) h4
    rw [norm_neg, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i1.integrableOn.const_mul _) ?_
    filter_upwards [(hf n).2] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; gcongr
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 h3

/-- **Proposition 1.** -/
theorem stability {p δ : ℕ → ℝ} {f u : ℕ → E d → ℝ} {uInf : E d → ℝ} (hp : ∀ n, 2 < p n)
    (hp2 : Tendsto p atTop (𝓝 2)) (hu : ∀ n, IsC1Solution (p n) (f n) (u n))
    (hf : ∀ n, LinfBound (ball 0 1) (δ n) (f n)) (hδ : Tendsto δ atTop (𝓝 0))
    (huInf : ContDiffOn ℝ 1 uInf (ball 0 1))
    (hconv : TendstoLocallyUniformlyOn (fun n => gradient (u n)) (gradient uInf) atTop (ball 0 1)) :
    ∀ φ, IsTestFunction (ball 0 (9 / 10)) φ →
      ∫ x in ball 0 (9 / 10), inner ℝ (gradient uInf x) (gradient φ x) = 0 := by
  have hsub : closedBall (0 : E d) (9 / 10) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E d) (9 / 10)).exists_bound_of_continuousOn
    ((continuousOn_gradient isOpen_ball huInf).mono hsub)
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _ hsub
    (isCompact_closedBall 0 (9 / 10))
  refine stability_core (B := M + 1) (by norm_num) hp hp2 hu ?_ (fun x hx => ?_) hf hδ
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 1 one_pos] with n hn x hx
    have h2 := hn x (ball_subset_closedBall hx)
    rw [dist_eq_norm, norm_sub_rev] at h2
    have := norm_sub_norm_le (gradient (u n) x) (gradient uInf x)
    linarith [hM x (ball_subset_closedBall hx)]
  · exact h1.tendsto_at (ball_subset_closedBall hx)

/-- A `C¹` function that is harmonic in the weak sense is a solution in the sense of distributions. -/
lemma isWeakPoisson_of_gradient {U : Set (E d)} (hU : IsOpen U) {v : E d → ℝ} (hv : ContDiffOn ℝ 1 v U)
    (h : ∀ φ, IsTestFunction U φ → ∫ x in U, inner ℝ (gradient v x) (gradient φ x) = 0) :
    IsWeakPoisson U 0 v := by
  intro φ hφ
  have hc : ∀ j, ContinuousOn (pd j v) U := fun j =>
    (hv.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have h1 := h φ hφ
  simp only [inner_eq_sum, gradient_apply] at h1
  rw [integral_finsetSum _ fun j _ => integrableOn_mul_test ((hc j).locallyIntegrableOn hU.measurableSet)
    (hφ.pd j)] at h1
  simp only [lap, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrableOn_mul_test
    (hv.continuousOn.locallyIntegrableOn hU.measurableSet) ((hφ.pd j).pd j),
    Finset.sum_congr rfl fun j _ => ibp_on hU hv (hφ.pd j) j, Finset.sum_neg_distrib, h1]
  simp

end PimentelRampassoSantos
