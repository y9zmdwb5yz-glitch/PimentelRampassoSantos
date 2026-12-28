module

public import PimentelRampassoSantos.Correctors

@[expose] public section

/-!
# Propositions 4 and 5: the critical regime

Proposition 3 is iterated at the scales `ρⁿ`. The induction in the paper drops the term
`|Du(0)| ρ^{(k+1)+α}`; here it is absorbed by the factor `2` in front of `|Du(0)| ρⁿ`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

lemma source_scale_le {r A α p : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hp : 2 < p) (hpα : α * (p - 1) ≤ 1)
    (hA : r ^ (1 + α) ≤ A) : r ^ p / A ^ (p - 1) ≤ 1 := by
  have h0 : 0 < r ^ (1 + α) := by positivity
  have hA0 : 0 < A := h0.trans_le hA
  rw [div_le_one (by positivity)]
  calc r ^ p ≤ r ^ ((1 + α) * (p - 1)) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    _ = (r ^ (1 + α)) ^ (p - 1) := Real.rpow_mul hr.le _ _
    _ ≤ A ^ (p - 1) := Real.rpow_le_rpow h0.le hA (by linarith)

lemma ball_sub_one {r : ℝ} (hr1 : r ≤ 1) : ball (0 : E d) r ⊆ ball 0 1 := ball_subset_ball hr1

lemma IsC1Solution.differentiableAt {p : ℝ} {f u : E d → ℝ} (h : IsC1Solution p f u) {x : E d}
    (hx : x ∈ ball (0 : E d) 1) : DifferentiableAt ℝ u x :=
  (h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

/-- Rescaling around the origin, with the bounds needed to stay in the normalized regime. -/
lemma rescale_origin {p N α r A : ℝ} {f u : E d → ℝ} (hp : 2 < p) (h : IsC1Solution p f u)
    (hf : LinfBound (ball 0 1) N f) (hr : 0 < r) (hr1 : r ≤ 1) (hpα : α * (p - 1) ≤ 1)
    (hA : r ^ (1 + α) ≤ A) {M : ℝ} (hM : ∀ x ∈ ball (0 : E d) r, |u x - u 0| ≤ M * A) :
    IsC1Solution p (fun y => r ^ p / A ^ (p - 1) * f (0 + r • y))
      (fun y => A⁻¹ * (u (0 + r • y) - u 0)) ∧
    LinfBound (ball 0 1) N (fun y => r ^ p / A ^ (p - 1) * f (0 + r • y)) ∧
    LinfBound (ball 0 1) M (fun y => A⁻¹ * (u (0 + r • y) - u 0)) ∧
    ∀ y ∈ ball (0 : E d) 1, gradient (fun y => A⁻¹ * (u (0 + r • y) - u 0)) y
      = (r / A) • gradient u (r • y) := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hsub := ball_sub_one (d := d) hr1
  have h1 := h.rescale hp hr hsub hA0 (u 0)
  refine ⟨h1, ?_, ?_, fun y hy => ?_⟩
  · refine (hf.aff hr hsub (by positivity)).mono ?_
    exact mul_le_of_le_one_left hf.nonneg (source_scale_le hr hr1 hp hpα hA)
  · refine LinfBound.of_pointwise (fun y hy => ?_) h1.contDiffOn.continuousOn
    rw [abs_mul, abs_of_pos (inv_pos.2 hA0), inv_mul_le_iff₀ hA0, mul_comm A]
    exact hM _ (mem_ball_affine hr hy)
  · rw [gradient_aff (h.differentiableAt (hsub (mem_ball_affine hr hy))), zero_add]

/-- **Proposition 4**, in the form `C (r^{1+α} + |Du(0)| r)`. -/
theorem oscillation_scales (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ (GradientEstimate d → ∃ ε : ℝ, 0 < ε ∧ α * (1 + ε) ≤ 1 ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ ball (0 : E d) r,
          |u x - u 0| ≤ C * (r ^ (1 + α) + ‖gradient u 0‖ * r)) := by
  obtain ⟨ρ, hρ, hρ4, hρα, H⟩ := oscillation (d := d) hd hα hα1
  have hρ1 : ρ < 1 := by linarith
  have hq : 0 < ρ ^ (1 + α) := by positivity
  have hq1 : ρ ^ (1 + α) ≤ 1 := Real.rpow_le_one hρ.le hρ1.le (by linarith)
  have hqρ : ρ ^ (1 + α) ≤ ρ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith : (1 : ℝ) ≤ 1 + α)
  have hC1 : 1 ≤ (ρ ^ (1 + α))⁻¹ := (one_le_inv₀ hq).2 hq1
  refine ⟨2 * (ρ ^ (1 + α))⁻¹, by linarith, fun hG => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H hG
  have hαi : 0 < 1 / α - 1 := by rw [sub_pos, one_lt_div hα]; exact hα1
  refine ⟨min ε₀ (1 / α - 1), lt_min hε₀ hαi, ?_, fun p N f u hp hs hu hf hsm r hr hr1 x hx => ?_⟩
  · calc α * (1 + min ε₀ (1 / α - 1)) ≤ α * (1 + (1 / α - 1)) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp; ring
  have hN := hf.nonneg
  have hsm0 := hsm.trans_le (min_le_left _ _)
  have hpα : α * (p - 1) ≤ 1 := by
    have : p - 1 ≤ 1 / α := by linarith [hsm.trans_le (min_le_right ε₀ (1 / α - 1))]
    calc α * (p - 1) ≤ α * (1 / α) := by gcongr
      _ = 1 := by field_simp
  set G := ‖gradient u 0‖ with hGdef
  have hG0 : 0 ≤ G := norm_nonneg _
  -- Step 1: discrete scales
  have key : ∀ n : ℕ, ∀ x ∈ ball (0 : E d) (ρ ^ (n + 1)),
      |u x - u 0| ≤ (ρ ^ (n + 1)) ^ (1 + α) + 2 * G * ρ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [zero_add, pow_one] at hx ⊢
      have := H p N f u hp hs hu hf hsm0 x hx
      have h2 : 0 ≤ G * ρ := by positivity
      linarith
    | succ n ih =>
      intro x hx
      set s := ρ ^ (n + 1) with hsdef
      have hs0 : 0 < s := by positivity
      have hs1 : s ≤ 1 := pow_le_one₀ hρ.le hρ1.le
      set A := s ^ (1 + α) + 2 * G * s with hAdef
      have hA : s ^ (1 + α) ≤ A := le_add_of_nonneg_right (by positivity)
      have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
      obtain ⟨h1, h2, h3, h4⟩ := rescale_origin hp hs hf hs0 hs1 hpα hA (M := 1)
        (by simpa only [one_mul] using ih)
      have hy : s⁻¹ • x ∈ ball (0 : E d) ρ := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_lt_iff₀ hs0]
        rwa [pow_succ] at hx
      have h5 := H p N _ _ hp h1 h3 h2 hsm0 _ hy
      rw [h4 0 (mem_ball_self one_pos)] at h5
      simp only [smul_zero, zero_add, sub_self, mul_zero, sub_zero, smul_smul,
        mul_inv_cancel₀ hs0.ne', one_smul] at h5
      rw [norm_smul, Real.norm_of_nonneg (by positivity), abs_mul, abs_of_pos (inv_pos.2 hA0),
        inv_mul_le_iff₀ hA0, ← hGdef] at h5
      have e1 : A * (ρ ^ (1 + α) + s / A * G * ρ) = A * ρ ^ (1 + α) + s * G * ρ := by field_simp
      have e2 : ρ ^ (1 + α) = ρ * ρ ^ α := by rw [Real.rpow_add hρ, Real.rpow_one]
      have e3 : (ρ ^ (n + 1 + 1)) ^ (1 + α) = s ^ (1 + α) * ρ ^ (1 + α) := by
        rw [pow_succ, Real.mul_rpow hs0.le hρ.le]
      have e4 : ρ ^ (n + 1 + 1) = s * ρ := pow_succ _ _
      rw [e1] at h5
      rw [e3, e4]
      refine h5.trans ?_
      have h6 : 2 * G * s * ρ ^ (1 + α) ≤ G * s * ρ := by
        rw [e2]
        have : 0 ≤ G * s * ρ := by positivity
        nlinarith
      rw [hAdef]; linarith
  -- Step 2: from discrete to continuous
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr hr1 hρ hρ1
  have hr0 : 0 ≤ G * r := by positivity
  rcases n with _ | n
  · have hx1 := ball_sub_one hr1 hx
    have a1 := hu.pointwise hs.contDiffOn.continuousOn x hx1
    have a2 := hu.pointwise hs.contDiffOn.continuousOn 0 (mem_ball_self one_pos)
    have a3 : ρ ^ (1 + α) ≤ r ^ (1 + α) := by
      refine Real.rpow_le_rpow hρ.le ?_ (by linarith)
      simpa using hn1.le
    calc |u x - u 0| ≤ 2 * ((ρ ^ (1 + α))⁻¹ * ρ ^ (1 + α)) := by
          rw [inv_mul_cancel₀ hq.ne']
          rw [abs_le] at *; constructor <;> linarith
      _ ≤ 2 * ((ρ ^ (1 + α))⁻¹ * (r ^ (1 + α) + G * r)) := by gcongr; linarith
      _ = _ := by ring
  · have h1 := key n x (ball_subset_ball hn2 hx)
    have h2 : (ρ ^ (n + 1)) ^ (1 + α) ≤ (ρ ^ (1 + α))⁻¹ * r ^ (1 + α) := by
      rw [le_inv_mul_iff₀ hq, ← Real.mul_rpow hρ.le (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      rw [mul_comm, ← pow_succ]; exact hn1.le
    have h3 : ρ ^ (n + 1) ≤ (ρ ^ (1 + α))⁻¹ * r := by
      rw [le_inv_mul_iff₀ hq]
      calc ρ ^ (1 + α) * ρ ^ (n + 1) ≤ ρ * ρ ^ (n + 1) := by gcongr
        _ = ρ ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1), mul_comm]
        _ ≤ r := hn1.le
    calc |u x - u 0| ≤ (ρ ^ (n + 1)) ^ (1 + α) + 2 * G * ρ ^ (n + 1) := h1
      _ ≤ (ρ ^ (1 + α))⁻¹ * r ^ (1 + α) + 2 * G * ((ρ ^ (1 + α))⁻¹ * r) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ (ρ ^ (1 + α))⁻¹ * r ^ (1 + α) := by positivity
          linarith

/-- **Proposition 4**, as written in the paper. -/
theorem oscillation_scales' (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ (GradientEstimate d → ∃ ε : ℝ, 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ ball (0 : E d) r,
          |u x - u 0| ≤ C * r ^ (1 + α) * (1 + ‖gradient u 0‖ * r ^ (-α))) := by
  obtain ⟨C, hC, H⟩ := oscillation_scales (d := d) hd hα hα1
  refine ⟨C, by linarith, fun hG => ?_⟩
  obtain ⟨ε, h0, -, H⟩ := H hG
  refine ⟨ε, h0, fun p N f u hp hs hu hf hsm r hr hr1 x hx => ?_⟩
  refine (H p N f u hp hs hu hf hsm r hr hr1 x hx).trans_eq ?_
  have e : r ^ (1 + α) * r ^ (-α) = r := by
    rw [← Real.rpow_add hr, add_neg_cancel_right, Real.rpow_one]
  linear_combination (-(C * ‖gradient u 0‖)) * e

/-- **Proposition 5.** -/
theorem oscillation_critical (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ (GradientEstimate d → ∃ ε : ℝ, 0 < ε ∧ α * (1 + ε) ≤ 1 ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ‖gradient u 0‖ ≤ r ^ α → ∀ x ∈ ball (0 : E d) r,
          |u x - u 0| ≤ C * r ^ (1 + α)) := by
  obtain ⟨C, hC, H⟩ := oscillation_scales (d := d) hd hα hα1
  refine ⟨2 * C, by linarith, fun hG => ?_⟩
  obtain ⟨ε, h0, h1, H⟩ := H hG
  refine ⟨ε, h0, h1, fun p N f u hp hs hu hf hsm r hr hr1 hg x hx => ?_⟩
  refine (H p N f u hp hs hu hf hsm r hr hr1 x hx).trans ?_
  have e : r ^ (1 + α) = r ^ α * r := by rw [add_comm, Real.rpow_add_one hr.ne']
  have : ‖gradient u 0‖ * r ≤ r ^ (1 + α) := by rw [e]; gcongr
  nlinarith

/-- In the critical regime the gradient is of order `r^α`. -/
lemma gradient_critical (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hG : GradientEstimate d) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ‖gradient u 0‖ ≤ r ^ α → ∀ x ∈ ball (0 : E d) (r / 2),
          ‖gradient u x‖ ≤ C * r ^ α := by
  obtain ⟨C₁, hC₁, H⟩ := oscillation_critical (d := d) hd hα hα1
  obtain ⟨ε₁, hε₁, hαε, H⟩ := H hG
  obtain ⟨p₀, β, C₂, hp₀, hp₃, hβ, hβ1, hC₂, hE, -⟩ := interior_estimate hG
  refine ⟨C₁ * C₂, min ε₁ (min (p₀ - 2) 1), one_le_mul_of_one_le_of_one_le hC₁ hC₂,
    lt_min hε₁ (lt_min (by linarith) one_pos), fun p N f u hp hs hu hf hsm r hr hr1 hg x hx => ?_⟩
  have hN := hf.nonneg
  have s1 := hsm.trans_le (min_le_left _ _)
  have s2 := hsm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have s3 := hsm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpα : α * (p - 1) ≤ 1 := by nlinarith
  have hr' : 0 < r ^ (1 + α) := by positivity
  have hA : r ^ (1 + α) ≤ C₁ * r ^ (1 + α) := le_mul_of_one_le_left hr'.le hC₁
  have hA0 : 0 < C₁ * r ^ (1 + α) := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := rescale_origin hp hs hf hr hr1 hpα hA (M := 1)
    (by simpa only [one_mul] using H p N f u hp hs hu hf s1 r hr hr1 hg)
  have hy : r⁻¹ • x ∈ ball (0 : E d) (1 / 2) := by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]; linarith
  have h5 := (hE p _ _ hp (by linarith) h1 h3 (h2.mono (by linarith))).bound_gradient _
    (ball_subset_ball (by norm_num) hy)
  rw [h4 _ (ball_subset_ball (by norm_num) hy), smul_smul, mul_inv_cancel₀ hr.ne', one_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hA0] at h5
  have e : r ^ (1 + α) = r * r ^ α := by rw [Real.rpow_add hr, Real.rpow_one]
  rw [e] at h5
  refine le_of_mul_le_mul_left (h5.trans_eq ?_) hr
  ring

end PimentelRampassoSantos
