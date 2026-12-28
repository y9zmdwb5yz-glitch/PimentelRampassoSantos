module

public import PimentelRampassoSantos.Noncritical

@[expose] public section

/-!
# Theorem 1

As in the paper, the size of `|Du(x₀)|` separates two regimes. If `r^α` is larger, Proposition 5 applies; if
it is smaller, the solution is rescaled by `λ = |Du(x₀)|^{1/α}` and the non-critical estimate applies. The
result is an excess decay for the gradient at every point, which gives its Hölder continuity.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

/-- Excess decay at the origin, in both regimes. -/
lemma excess_decay (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hG : GradientEstimate d) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
      LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε → ‖gradient u 0‖ ≤ 1 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
        ∫ y in ball (0 : E d) 1, ‖gradient u (r • y) - gradient u 0‖ ^ 2 ≤ C * (r ^ α) ^ 2 := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, H₁⟩ := gradient_critical (d := d) hd hα hα1 hG
  obtain ⟨C₂, hC₂, H₂⟩ := oscillation_critical (d := d) hd hα hα1
  obtain ⟨ε₂, hε₂, hαε, H₂⟩ := H₂ hG
  obtain ⟨C₃, ε₃, hC₃, hε₃, H₃⟩ := excess_noncritical hd hα hα1 hG C₂ hC₂
  have hvb := vb_pos (d := d)
  have hfin := isFiniteMeasure_ball (d := d) 1
  refine ⟨((C₁ + 1) * 2) ^ 2 * vb d + C₃, min ε₁ (min (min ε₂ 1) ε₃), by positivity,
    lt_min hε₁ (lt_min (lt_min hε₂ one_pos) hε₃), fun p N f u hp hs hu hf hsm hg1 r hr hr2 => ?_⟩
  have hN := hf.nonneg
  have s1 := hsm.trans_le (min_le_left _ _)
  have s2 := hsm.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have s3 := hsm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrα : 0 < r ^ α := by positivity
  rcases le_or_gt ‖gradient u 0‖ ((2 * r) ^ α) with hcr | hcr
  · -- the critical regime
    have h2r : (2 * r) ^ α ≤ 2 * r ^ α := by
      rw [Real.mul_rpow (by norm_num) hr.le]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le
    have hb : ∀ y ∈ ball (0 : E d) 1, ‖gradient u (r • y) - gradient u 0‖ ≤ (C₁ + 1) * 2 * r ^ α := by
      intro y hy
      have hy' : r • y ∈ ball (0 : E d) (2 * r / 2) := by
        rw [mem_ball_zero_iff] at *
        rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
      have h1 := H₁ p N f u hp hs hu hf s1 (2 * r) (by linarith) (by linarith) hcr _ hy'
      calc _ ≤ ‖gradient u (r • y)‖ + ‖gradient u 0‖ := norm_sub_le _ _
        _ ≤ C₁ * (2 * r) ^ α + (2 * r) ^ α := by gcongr
        _ = (C₁ + 1) * (2 * r) ^ α := by ring
        _ ≤ (C₁ + 1) * (2 * r ^ α) := by gcongr
        _ = _ := by ring
    calc _ ≤ ∫ y in ball (0 : E d) 1, ((C₁ + 1) * 2 * r ^ α) ^ 2 := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
            (integrable_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          have := hb y hy
          gcongr
      _ = ((C₁ + 1) * 2) ^ 2 * vb d * (r ^ α) ^ 2 := by simp [vb, Measure.real]; ring
      _ ≤ _ := by gcongr; linarith
  · -- the non-critical regime
    set G := ‖gradient u 0‖ with hGd
    have hG0 : 0 < G := lt_trans (by positivity) hcr
    set l := G ^ (1 / α) with hl
    have hl0 : 0 < l := by positivity
    have hlα : l ^ α = G := by
      rw [hl, ← Real.rpow_mul hG0.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hl1 : l ≤ 1 := Real.rpow_le_one hG0.le hg1 (by positivity)
    have hrl : 2 * r < l := by
      by_contra hcon
      push Not at hcon
      have := Real.rpow_le_rpow hl0.le hcon hα.le
      rw [hlα] at this; linarith
    have hpα : α * (p - 1) ≤ 1 := by nlinarith
    have e : l ^ (1 + α) = l * G := by rw [Real.rpow_add hl0, Real.rpow_one, hlα]
    obtain ⟨h1, h2, h3, h4⟩ := rescale_origin hp hs hf hl0 hl1 hpα (le_refl (l ^ (1 + α))) (M := C₂)
      (H₂ p N f u hp hs hu hf s2 l hl0 hl1 (by rw [hlα]))
    have hc : l / l ^ (1 + α) = G⁻¹ := by rw [e]; field_simp
    rw [hc] at h4
    have h40 := h4 0 (mem_ball_self one_pos)
    rw [smul_zero] at h40
    have hrl2 : r / l ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
    have h5 := H₃ p N _ _ hp h1 h3 h2 s3 (by
      rw [h40, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hG0.le), ← hGd, inv_mul_cancel₀ hG0.ne'])
      (r / l) (by positivity) hrl2
    have e2 : ∫ y in ball (0 : E d) 1, ‖gradient (fun y => (l ^ (1 + α))⁻¹ * (u (0 + l • y) - u 0))
          ((r / l) • y) - gradient (fun y => (l ^ (1 + α))⁻¹ * (u (0 + l • y) - u 0)) 0‖ ^ 2
        = (G⁻¹) ^ 2 * ∫ y in ball (0 : E d) 1, ‖gradient u (r • y) - gradient u 0‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hy' : (r / l) • y ∈ ball (0 : E d) 1 := by
        rw [mem_ball_zero_iff] at *
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have : 0 < r / l := by positivity
        nlinarith
      rw [h40, h4 _ hy', smul_smul, mul_div_cancel₀ _ hl0.ne', ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hG0.le), mul_pow]
    rw [e2, Real.div_rpow hr.le hl0.le, hlα, inv_pow, inv_mul_le_iff₀ (by positivity)] at h5
    calc _ ≤ G ^ 2 * (C₃ * (r ^ α / G) ^ 2) := h5
      _ = C₃ * (r ^ α) ^ 2 := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- Theorem 1 for normalized solutions of class `C¹`. -/
theorem main_normalized (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hG : GradientEstimate d) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
      LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
      C1Bound (ball 0 (1 / 2)) α C u := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, H⟩ := excess_decay (d := d) hd hα hα1 hG
  obtain ⟨p₀, β, Ci, hp₀, hp₃, hβ, hβ1, hCi, hE, -⟩ := interior_estimate hG
  have hvb := vb_pos (d := d)
  have hfin := isFiniteMeasure_ball (d := d) 1
  set C₂ := (4 * Ci) ^ 2 * C₁ * 16 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set C₃ := √((2 + 8 * 2 ^ d) * C₂ / vb d) with hC₃
  have hC₃0 : 0 ≤ C₃ := Real.sqrt_nonneg _
  refine ⟨C₃ + 32 * Ci + 1, min ε₁ (min (p₀ - 2) 1), by linarith,
    lt_min hε₁ (lt_min (by linarith) one_pos), fun p N f u hp hs hu hf hsm => ?_⟩
  have hN := hf.nonneg
  have s1 := hsm.trans_le (min_le_left _ _)
  have s2 := hsm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have s3 := hsm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hest := hE p f u hp (by linarith) hs hu (hf.mono (by linarith))
  have hs1 : ball (0 : E d) (1 / 2) ⊆ ball 0 (19 / 20) := ball_subset_ball (by norm_num)
  have hs2 : ball (0 : E d) (19 / 20) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hVc : ContinuousOn (gradient u) (ball 0 1) := continuousOn_gradient isOpen_ball hs.contDiffOn
  -- excess decay at every point of `B_{1/2}`
  have key : ∀ x ∈ ball (0 : E d) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ 1 / 8 →
      ∫ y in ball (0 : E d) 1, ‖gradient u (x + t • y) - gradient u x‖ ^ 2 ≤ C₂ * (t ^ α) ^ 2 := by
    intro x hx t ht ht8
    have hsub : ball x (1 / 4) ⊆ ball (0 : E d) 1 := fun z hz => by
      rw [mem_ball_zero_iff] at *
      rw [mem_ball, dist_eq_norm] at hz
      have := norm_sub_norm_le z x
      linarith
    have hCi0 : 0 < Ci := by linarith
    have h1 := hs.rescale hp (by norm_num : (0 : ℝ) < 1 / 4) hsub hCi0 0
    have b1 : LinfBound (ball 0 1) 1 fun y => Ci⁻¹ * (u (x + (1 / 4 : ℝ) • y) - 0) := by
      simp only [sub_zero]
      refine (hu.aff (by norm_num) hsub (inv_nonneg.2 hCi0.le)).mono ?_
      rw [mul_one]; exact inv_le_one_of_one_le₀ hCi
    have b2 : LinfBound (ball 0 1) N fun y =>
        (1 / 4 : ℝ) ^ p / Ci ^ (p - 1) * f (x + (1 / 4 : ℝ) • y) := by
      refine (hf.aff (by norm_num) hsub (by positivity)).mono (mul_le_of_le_one_left hN ?_)
      rw [div_le_one (by positivity)]
      exact (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)).trans
        (Real.one_le_rpow hCi (by linarith))
    have gr : ∀ y ∈ ball (0 : E d) 1, gradient (fun y => Ci⁻¹ * (u (x + (1 / 4 : ℝ) • y) - 0)) y
        = (1 / 4 / Ci) • gradient u (x + (1 / 4 : ℝ) • y) := fun y hy =>
      gradient_aff (hs.differentiableAt (hsub (mem_ball_affine (by norm_num) hy))) _ _
    have g0 := gr 0 (mem_ball_self one_pos)
    rw [smul_zero, add_zero] at g0
    have h2 := H p N _ _ hp h1 b1 b2 s1 (by
      rw [g0, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hCi0]
      linarith [hest.bound_gradient x (hs1 hx)]) (4 * t) (by linarith) (by linarith)
    have e : ∫ y in ball (0 : E d) 1, ‖gradient (fun y => Ci⁻¹ * (u (x + (1 / 4 : ℝ) • y) - 0)) ((4 * t) • y)
          - gradient (fun y => Ci⁻¹ * (u (x + (1 / 4 : ℝ) • y) - 0)) 0‖ ^ 2
        = (1 / 4 / Ci) ^ 2 * ∫ y in ball (0 : E d) 1, ‖gradient u (x + t • y) - gradient u x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hy' : (4 * t) • y ∈ ball (0 : E d) 1 := by
        rw [mem_ball_zero_iff] at *
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
      have e1 : (1 / 4 : ℝ) • (4 * t) • y = t • y := by rw [smul_smul]; congr 1; ring
      rw [g0, gr _ hy', e1, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have h4t : (4 * t) ^ α ≤ 4 * t ^ α := by
      rw [Real.mul_rpow (by norm_num) ht.le]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα1.le
    rw [e] at h2
    have h3 : (1 / 4 / Ci) ^ 2 * ∫ y in ball (0 : E d) 1, ‖gradient u (x + t • y) - gradient u x‖ ^ 2
        ≤ C₁ * (4 * t ^ α) ^ 2 := h2.trans (by gcongr)
    calc _ = (4 * Ci) ^ 2 * ((1 / 4 / Ci) ^ 2 *
          ∫ y in ball (0 : E d) 1, ‖gradient u (x + t • y) - gradient u x‖ ^ 2) := by field_simp
      _ ≤ (4 * Ci) ^ 2 * (C₁ * (4 * t ^ α) ^ 2) := by gcongr
      _ = _ := by rw [hC₂]; ring
  refine ⟨hest.contDiffOn.mono hs1, fun x hx => ?_, fun x hx => ?_, fun x hx x' hx' => ?_⟩
  · have := hu.pointwise hs.contDiffOn.continuousOn x (hs2 (hs1 hx)); linarith
  · have := hest.bound_gradient x (hs1 hx); linarith
  set t := ‖x - x'‖ with ht
  rcases (norm_nonneg (x - x')).eq_or_lt with h0 | h0
  · rw [← ht] at h0
    have : x = x' := by rw [← sub_eq_zero, ← norm_eq_zero, ← ht, ← h0]
    rw [this, sub_self, norm_zero]; positivity
  rw [← ht] at h0
  have htα : 0 < t ^ α := by positivity
  rcases le_or_gt t (1 / 16) with ht16 | ht16
  · have hii : ∀ z ∈ ball (0 : E d) (1 / 2), ∀ s : ℝ, 0 < s → s ≤ 1 / 8 → ∀ c : E d,
        IntegrableOn (fun x => ‖gradient u x - c‖ ^ 2) (ball z s) := by
      intro z hz s hs0 hs8 c
      have hsub : closedBall z s ⊆ ball (0 : E d) 1 := fun y hy => by
        rw [mem_ball_zero_iff] at *
        rw [mem_closedBall, dist_eq_norm] at hy
        have := norm_sub_norm_le y z
        linarith
      exact ((((hVc.mono hsub).sub continuousOn_const).norm.pow 2).integrableOn_compact
        (isCompact_closedBall z s)).mono_set ball_subset_closedBall
    have hcov := fun (z : E d) (s : ℝ) (hs0 : 0 < s) (c : E d) =>
      integral_ball_scale z hs0 fun x => ‖gradient u x - c‖ ^ 2
    have hsub : ball x' t ⊆ ball x (2 * t) := fun y hy => by
      rw [mem_ball] at *
      have := dist_triangle y x' x
      rw [dist_comm x' x, dist_eq_norm x x', ← ht] at this
      linarith
    have a1 := key x' hx' t h0 (by linarith)
    have a2 := key x hx (2 * t) (by linarith) (by linarith)
    have a3 : ∫ y in ball (0 : E d) 1, ‖gradient u (x' + t • y) - gradient u x‖ ^ 2
        ≤ 2 ^ d * ∫ y in ball (0 : E d) 1, ‖gradient u (x + (2 * t) • y) - gradient u x‖ ^ 2 := by
      rw [hcov x' t h0, hcov x (2 * t) (by linarith), ← mul_assoc]
      have e : 2 ^ d * ((2 * t) ^ d)⁻¹ = (t ^ d)⁻¹ := by rw [mul_pow]; field_simp
      rw [e]
      gcongr
      · exact Eventually.of_forall fun x => by positivity
      · exact hii x hx (2 * t) (by linarith) (by linarith) _
    have h2t : (2 * t) ^ α ≤ 2 * t ^ α := by
      rw [Real.mul_rpow (by norm_num) h0.le]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le
    have hi : ∀ c : E d, IntegrableOn (fun y => ‖gradient u (x' + t • y) - c‖ ^ 2) (ball 0 1) := by
      intro c
      have hsub1 : closedBall x' t ⊆ ball (0 : E d) 1 := fun y hy => by
        rw [mem_ball_zero_iff] at *
        rw [mem_closedBall, dist_eq_norm] at hy
        have := norm_sub_norm_le y x'
        linarith
      have hm : MapsTo (fun y : E d => x' + t • y) (closedBall 0 1) (ball 0 1) := fun y hy => by
        refine hsub1 ?_
        rw [mem_closedBall_zero_iff] at hy
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0.le]
        nlinarith
      exact (((((hVc.comp (by fun_prop) hm).sub continuousOn_const).norm.pow 2)).integrableOn_compact
        (isCompact_closedBall (0 : E d) 1)).mono_set ball_subset_closedBall
    have a4 : ‖gradient u x - gradient u x'‖ ^ 2 * vb d ≤ (2 + 8 * 2 ^ d) * C₂ * (t ^ α) ^ 2 := by
      calc ‖gradient u x - gradient u x'‖ ^ 2 * vb d
          = ∫ _ in ball (0 : E d) 1, ‖gradient u x - gradient u x'‖ ^ 2 := by
            simp [vb, Measure.real, mul_comm]
        _ ≤ ∫ y in ball (0 : E d) 1, (2 * ‖gradient u (x' + t • y) - gradient u x‖ ^ 2
              + 2 * ‖gradient u (x' + t • y) - gradient u x'‖ ^ 2) :=
            integral_mono (integrable_const _) (((hi _).const_mul 2).add ((hi _).const_mul 2))
              fun y => norm_sub_sq_le _ _ _
        _ = 2 * (∫ y in ball (0 : E d) 1, ‖gradient u (x' + t • y) - gradient u x‖ ^ 2)
              + 2 * ∫ y in ball (0 : E d) 1, ‖gradient u (x' + t • y) - gradient u x'‖ ^ 2 := by
            rw [integral_add ((hi _).const_mul 2) ((hi _).const_mul 2), integral_const_mul,
              integral_const_mul]
        _ ≤ 2 * (2 ^ d * (C₂ * (2 * t ^ α) ^ 2)) + 2 * (C₂ * (t ^ α) ^ 2) := by
            gcongr
            refine a3.trans ?_
            gcongr
            refine a2.trans ?_
            gcongr
        _ = _ := by ring
    have a5 : ‖gradient u x - gradient u x'‖ ≤ C₃ * t ^ α := by
      have h1 : ‖gradient u x - gradient u x'‖ ^ 2 ≤ (2 + 8 * 2 ^ d) * C₂ / vb d * (t ^ α) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hvb]; exact a4
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq htα.le] at h2
    refine a5.trans ?_
    gcongr; linarith
  · have h1 : 1 ≤ 16 * t ^ α := by
      have h2 : 1 ≤ (16 * t) ^ α := Real.one_le_rpow (by linarith) hα.le
      rw [Real.mul_rpow (by norm_num) h0.le] at h2
      have h3 : (16 : ℝ) ^ α ≤ 16 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hα1.le
      nlinarith
    calc _ ≤ ‖gradient u x‖ + ‖gradient u x'‖ := norm_sub_le _ _
      _ ≤ 2 * Ci * 1 := by linarith [hest.bound_gradient x (hs1 hx), hest.bound_gradient x' (hs1 hx')]
      _ ≤ 2 * Ci * (16 * t ^ α) := by gcongr
      _ = 32 * Ci * t ^ α := by ring
      _ ≤ _ := by gcongr; linarith

/-- **Theorem 1.** -/
theorem main (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hG : GradientEstimate d) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (p M N : ℝ) (f u : E d → ℝ) (Du : E d → E d), 2 < p → p - 2 < ε →
      IsWeakSolution p f u Du → LinfBound (ball 0 1) M u → LinfBound (ball 0 1) N f →
      ∃ w : E d → ℝ, u =ᵐ[volume.restrict (ball 0 1)] w ∧ IsC1Solution p f w ∧
        C1Bound (ball 0 (1 / 2)) α (C * (M + N ^ (1 / (p - 1)))) w := by
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := main_normalized (d := d) hd hα hα1 hG
  obtain ⟨p₀, β, Ci, hp₀, hp₃, hβ, hβ1, hCi, -, hR⟩ := interior_estimate hG
  set ε := min (ε₀ / 2) (min (p₀ - 2) (1 / 2)) with hεd
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hε1 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε2 : ε ≤ ε₀ / 2 := min_le_left _ _
  refine ⟨ε, C / ε, hε, by positivity, fun p M N f u Du hp hpε hs hu hf => ?_⟩
  have hM := hu.nonneg
  have hN := hf.nonneg
  obtain ⟨w, hw1, hw2⟩ := hR p f u Du M N hp
    (by linarith [(min_le_right (ε₀ / 2) _).trans (min_le_left (p₀ - 2) (1 / 2))]) hs hu hf
  refine ⟨w, hw1, hw2, ?_⟩
  have hwM : LinfBound (ball 0 1) M w :=
    ⟨hw2.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_ball, by
      filter_upwards [hu.2, hw1] with x h1 h2; rwa [← h2]⟩
  set K := M + N ^ (1 / (p - 1)) with hK
  have hNp : 0 ≤ N ^ (1 / (p - 1)) := by positivity
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ K' : ℝ, K < K' → C1Bound (ball 0 (1 / 2)) α (C / ε * K') w := by
    intro K' hK'
    have hK'0 : 0 < K' := by linarith
    set A := K' / ε with hA
    have hA0 : 0 < A := by positivity
    have h1 := hw2.rescale hp one_pos subset_rfl hA0 (x₀ := 0) 0
    have b1 : LinfBound (ball 0 1) 1 fun y => A⁻¹ * (w (0 + (1 : ℝ) • y) - 0) := by
      simp only [sub_zero]
      refine (hwM.aff one_pos subset_rfl (inv_nonneg.2 hA0.le)).mono ?_
      rw [inv_mul_le_iff₀ hA0, mul_one, hA, le_div_iff₀ hε]
      nlinarith
    have b2 : LinfBound (ball 0 1) ε fun y => 1 ^ p / A ^ (p - 1) * f (0 + (1 : ℝ) • y) := by
      refine (hf.aff one_pos subset_rfl (by positivity)).mono ?_
      rw [Real.one_rpow, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), hA,
        Real.div_rpow hK'0.le hε.le]
      have a1 : N ≤ K' ^ (p - 1) := by
        calc N = (N ^ (1 / (p - 1))) ^ (p - 1) := by
              rw [← Real.rpow_mul hN, one_div_mul_cancel (by linarith), Real.rpow_one]
          _ ≤ K' ^ (p - 1) := Real.rpow_le_rpow hNp (by linarith) (by linarith)
      have a2 : ε ^ (p - 1) ≤ ε := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hε (by linarith) (by linarith : (1 : ℝ) ≤ p - 1)
      have a3 : 0 < ε ^ (p - 1) := by positivity
      rw [mul_div_assoc', le_div_iff₀ a3]
      calc N * ε ^ (p - 1) ≤ K' ^ (p - 1) * ε := by gcongr
        _ = _ := mul_comm _ _
    have h2 := H p ε _ _ hp h1 b1 b2 (by linarith)
    have hs1 : ball (0 : E d) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
    have gr : ∀ y ∈ ball (0 : E d) (1 / 2), gradient w y
        = A • gradient (fun y => A⁻¹ * (w (0 + (1 : ℝ) • y) - 0)) y := fun y hy => by
      rw [gradient_aff (by simpa using hw2.differentiableAt (hs1 hy)), smul_smul]
      simp [hA0.ne']
    have e : C / ε * K' = A * C := by rw [hA]; ring
    rw [e]
    refine ⟨hw2.contDiffOn.mono hs1, fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
    · have h3 := h2.bound x hx
      simp only [zero_add, one_smul, sub_zero] at h3
      rwa [abs_mul, abs_of_pos (inv_pos.2 hA0), inv_mul_le_iff₀ hA0] at h3
    · rw [gr x hx, norm_smul, Real.norm_of_nonneg hA0.le]
      gcongr; exact h2.bound_gradient x hx
    · rw [gr x hx, gr y hy, ← smul_sub, norm_smul, Real.norm_of_nonneg hA0.le, mul_assoc]
      gcongr; exact h2.holder_gradient x hx y hy
  have lim : ∀ a b : ℝ, (∀ K' : ℝ, K < K' → a ≤ C / ε * K' * b) → a ≤ C / ε * K * b := by
    intro a b h
    have h1 : Continuous fun K' : ℝ => C / ε * K' * b := by fun_prop
    exact ge_of_tendsto ((h1.tendsto K).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi K) fun K' hK' => h K' hK')
  refine ⟨(key (K + 1) (by linarith)).contDiffOn, fun x hx => ?_, fun x hx => ?_, fun x hx y hy =>
    lim _ _ fun K' h => (key K' h).holder_gradient x hx y hy⟩
  · simpa using lim _ 1 fun K' h => by simpa using (key K' h).bound x hx
  · simpa using lim _ 1 fun K' h => by simpa using (key K' h).bound_gradient x hx

end PimentelRampassoSantos
