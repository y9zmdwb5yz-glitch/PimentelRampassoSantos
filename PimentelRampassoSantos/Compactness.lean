module

public import PimentelRampassoSantos.Tools

@[expose] public section

/-!
# Compactness in `C¹`

A sequence bounded in `C^{1,β}(Ū)` has a subsequence that converges on `Ū`, together with its first
derivatives in `U`, to a `C¹` function with the same bounds.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PimentelRampassoSantos

variable {d : ℕ}

/-- First-order expansion of a `C^{1,β}` function. -/
lemma C1HolderBound.expansion {U : Set (E d)} (hU : IsOpen U) {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    {v : E d → ℝ} (h : C1HolderBound U β C v) {x : E d} {r : ℝ} (hr : ball x r ⊆ U) {e : E d}
    (he : ‖e‖ < r) : |v (x + e) - v x - fderiv ℝ v x e| ≤ C * ‖e‖ ^ β * ‖e‖ := by
  have hsub : closedBall x ‖e‖ ⊆ U := (closedBall_subset_ball he).trans hr
  have hx : x ∈ U := hsub (mem_closedBall_self (norm_nonneg _))
  have := (convex_closedBall x ‖e‖).norm_image_sub_le_of_norm_fderiv_le' (f := v) (𝕜 := ℝ)
    (φ := fderiv ℝ v x) (C := C * ‖e‖ ^ β) (x := x) (y := x + e)
    (fun y hy => (h.contDiffOn.contDiffAt (hU.mem_nhds (hsub hy))).differentiableAt (by simp))
    (fun y hy => (h.holder_deriv y (hsub hy) x hx).trans (by
      have : ‖y - x‖ ≤ ‖e‖ := by simpa [dist_eq_norm] using hy
      gcongr)) (mem_closedBall_self (norm_nonneg _)) (by simp)
  rwa [add_sub_cancel_left] at this

/-- Equi-Lipschitz bounded functions on `Ū` have uniformly convergent subsequences. -/
lemma exists_subseq_uniform {U : Set (E d)} (hb : Bornology.IsBounded U) {C : ℝ}
    {v : ℕ → E d → ℝ} (h1 : ∀ n, ∀ x ∈ closure U, |v n x| ≤ C)
    (h2 : ∀ n, ∀ x ∈ closure U, ∀ y ∈ closure U, |v n x - v n y| ≤ C * ‖x - y‖) :
    ∃ (φ : ℕ → ℕ) (w : E d → ℝ), StrictMono φ ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ closure U, |v (φ n) x - w x| < ε := by
  classical
  have hXc : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hb.isCompact_closure
  have hcont : ∀ n, Continuous fun x : closure U => v n x := fun n => by
    refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    refine (h2 n x x.2 y y.2).trans ?_
    gcongr; exact Real.le_coe_toNNReal C
  let f : ℕ → closure U →ᵇ ℝ := fun n => BoundedContinuousFunction.mkOfCompact ⟨_, hcont n⟩
  have hf : ∀ n (x : closure U), f n x = v n x := fun n x => rfl
  have hcomp : IsCompact (closure (range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) C) (isCompact_closedBall _ _) _ ?_ ?_
    · rintro g x ⟨n, rfl⟩
      rw [hf, mem_closedBall_zero_iff]; exact h1 n x x.2
    · refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.2 fun ε hε => ?_)
      refine ⟨ε / (|C| + 1), by positivity, fun x y hxy g => ?_⟩
      obtain ⟨g, n, rfl⟩ := g
      rw [Subtype.dist_eq, dist_eq_norm, lt_div_iff₀ (by positivity)] at hxy
      rw [Real.dist_eq]
      refine (h2 n x x.2 y y.2).trans_lt ?_
      nlinarith [le_abs_self C, norm_nonneg ((x : E d) - y)]
  obtain ⟨g, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨φ, fun x => if hx : x ∈ closure U then g ⟨x, hx⟩ else 0, hφ, fun ε hε => ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε] with n hn x hx
  rw [dite_eq_left hx]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := f (φ n)) (g := g) ⟨x, hx⟩).trans_lt hn

lemma opNorm_le_of_small {T : E d →L[ℝ] ℝ} {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    (h : ∀ e : E d, ‖e‖ = t → |T e| ≤ A * t) : ‖T‖ ≤ A := by
  refine T.opNorm_le_bound hA fun e => ?_
  rcases eq_or_ne e 0 with rfl | he
  · simp
  have hen : 0 < ‖e‖ := norm_pos_iff.2 he
  have h1 := h ((t / ‖e‖) • e) (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp)
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hen] at h1
  rw [Real.norm_eq_abs]
  exact le_of_mul_le_mul_left (by linarith) ht

/-- `C¹` compactness. -/
lemma exists_subseq_C1 {U : Set (E d)} (hU : IsOpen U) (hb : Bornology.IsBounded U) {β C : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C) {v : ℕ → E d → ℝ} (h : ∀ n, C1HolderBound U β C (v n)) :
    ∃ (φ : ℕ → ℕ) (w : E d → ℝ), StrictMono φ ∧ C1HolderBound U β C w ∧
      (∀ x ∈ closure U, Tendsto (fun n => v (φ n) x) atTop (𝓝 (w x))) ∧
      ∀ x ∈ U, Tendsto (fun n => fderiv ℝ (v (φ n)) x) atTop (𝓝 (fderiv ℝ w x)) := by
  obtain ⟨φ, w, hφ, hw⟩ := exists_subseq_uniform hb (fun n => (h n).bound) (fun n => (h n).lipschitz)
  have hpt : ∀ x ∈ closure U, Tendsto (fun n => v (φ n) x) atTop (𝓝 (w x)) := fun x hx => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hw ε hε] with n hn using hn x hx
  have hcau : ∀ x ∈ U, CauchySeq fun n => fderiv ℝ (v (φ n)) x := by
    intro x hx
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hU x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨t, ht, htr, htε⟩ : ∃ t : ℝ, 0 < t ∧ t < r ∧ C * t ^ β ≤ ε / 8 := by
      have h1 : Tendsto (fun t : ℝ => C * t ^ β) (𝓝 0) (𝓝 0) := by
        have : ContinuousAt (fun t : ℝ => C * t ^ β) 0 :=
          continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hβ.le))
        have h2 := this.tendsto
        simp only [Real.zero_rpow hβ.ne', mul_zero] at h2
        exact h2
      have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ β < ε / 8 :=
        (h1.eventually (gt_mem_nhds (by positivity))).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ht1, ht2⟩ := (h2.and (Ioo_mem_nhdsGT hr)).exists
      exact ⟨t, ht2.1, ht2.2, ht1.le⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw (ε * t / 16) (by positivity))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    refine (opNorm_le_of_small (A := ε / 2) ht (by positivity) fun e he => ?_).trans_lt (by linarith)
    have hxe : x + e ∈ U := hr' (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, he]; exact htr)
    have a1 := (h (φ m)).expansion hU hβ hC hr' (e := e) (by rw [he]; exact htr)
    have a2 := (h (φ n)).expansion hU hβ hC hr' (e := e) (by rw [he]; exact htr)
    have b1 := hN m hm x (subset_closure hx)
    have b2 := hN n hn x (subset_closure hx)
    have b3 := hN m hm _ (subset_closure hxe)
    have b4 := hN n hn _ (subset_closure hxe)
    rw [he] at a1 a2
    have a3 : C * t ^ β * t ≤ ε / 8 * t := by gcongr
    have e1 : (fderiv ℝ (v (φ m)) x - fderiv ℝ (v (φ n)) x) e
        = fderiv ℝ (v (φ m)) x e - fderiv ℝ (v (φ n)) x e := rfl
    rw [e1]
    rw [abs_le] at a1 a2 ⊢
    rw [abs_lt] at b1 b2 b3 b4
    constructor <;> linarith
  have hG : ∀ x ∈ U, ∃ G, Tendsto (fun n => fderiv ℝ (v (φ n)) x) atTop (𝓝 G) := fun x hx =>
    cauchySeq_tendsto_of_complete (hcau x hx)
  have hder : ∀ x ∈ U, ∀ G, Tendsto (fun n => fderiv ℝ (v (φ n)) x) atTop (𝓝 G) → HasFDerivAt w G x := by
    intro x hx G hG
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hU x hx
    have key : ∀ e : E d, ‖e‖ < r → |w (x + e) - w x - G e| ≤ C * ‖e‖ ^ β * ‖e‖ := by
      intro e he
      have hxe : x + e ∈ U := hr' (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact he)
      have hlim := (((hpt _ (subset_closure hxe)).sub (hpt x (subset_closure hx))).sub
        (((ContinuousLinearMap.apply ℝ ℝ e).continuous.tendsto G).comp hG)).abs
      exact le_of_tendsto hlim (Eventually.of_forall fun n => (h (φ n)).expansion hU hβ hC hr' he)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hg : Tendsto (fun e : E d => C * ‖e‖ ^ β) (𝓝 0) (𝓝 0) := by
      have : ContinuousAt (fun e : E d => C * ‖e‖ ^ β) 0 :=
        continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inr hβ.le))
      have h2 := this.tendsto
      simp only [norm_zero, Real.zero_rpow hβ.ne', mul_zero] at h2
      exact h2
    filter_upwards [hg.eventually (gt_mem_nhds hε), ball_mem_nhds (0 : E d) hr] with e h1 h2
    refine (key e (by simpa using h2)).trans ?_
    gcongr
  have hlimD : ∀ x ∈ U, Tendsto (fun n => fderiv ℝ (v (φ n)) x) atTop (𝓝 (fderiv ℝ w x)) := by
    intro x hx
    obtain ⟨G, hG'⟩ := hG x hx
    rw [(hder x hx G hG').fderiv]; exact hG'
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ w x := fun x hx => (hder x hx _ (hlimD x hx)).differentiableAt
  have hlip : ∀ x ∈ closure U, ∀ y ∈ closure U, |w x - w y| ≤ C * ‖x - y‖ := fun x hx y hy =>
    le_of_tendsto ((hpt x hx).sub (hpt y hy)).abs (Eventually.of_forall fun n => (h (φ n)).lipschitz x hx y hy)
  have hhol : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ C * ‖x - y‖ ^ β := fun x hx y hy =>
    le_of_tendsto ((hlimD x hx).sub (hlimD y hy)).norm
      (Eventually.of_forall fun n => (h (φ n)).holder_deriv x hx y hy)
  refine ⟨φ, w, hφ, ⟨?_, ?_, ?_, hlip, ?_, hhol⟩, hpt, hlimD⟩
  · refine (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]; exact hlip x hx y hy
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hdiff x hx).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    intro x hx
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun y : E d => C * ‖y - x‖ ^ β) (𝓝[U] x) (𝓝 0) := by
      have : ContinuousAt (fun y : E d => C * ‖y - x‖ ^ β) x :=
        continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hβ.le))
      have h2 := this.tendsto
      simp only [sub_self, norm_zero, Real.zero_rpow hβ.ne', mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hg
    filter_upwards [self_mem_nhdsWithin] with y hy using hhol y hy x hx
  · exact fun x hx => le_of_tendsto (hpt x hx).abs (Eventually.of_forall fun n => (h (φ n)).bound x hx)
  · exact fun x hx => le_of_tendsto (hlimD x hx).norm
      (Eventually.of_forall fun n => (h (φ n)).bound_deriv x hx)

end PimentelRampassoSantos
