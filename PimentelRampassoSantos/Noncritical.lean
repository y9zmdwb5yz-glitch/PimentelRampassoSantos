module

public import PimentelRampassoSantos.Critical
public import PimentelRampassoSantos.Decay

@[expose] public section

/-!
# The non-critical regime

If `|Dv(0)| = 1`, the equation is a small perturbation of the Laplace equation near the origin, and the
gradient has an excess decay of order `α` in `L²`. This proves the statement of Section 4.2 for which the
paper refers to standard results.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

/-- Averages over balls, written in the unit ball. -/
lemma integral_ball_scale (x₀ : E d) {s : ℝ} (hs : 0 < s) (F : E d → ℝ) :
    ∫ y in ball 0 1, F (x₀ + s • y) = (s ^ d)⁻¹ * ∫ x in ball x₀ s, F x := by
  rw [← integral_indicator measurableSet_ball, ← integral_rescale _ x₀ hs, integral_const_mul,
    ← integral_indicator measurableSet_ball]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : x₀ + s • s⁻¹ • (x - x₀) = x := by simp [smul_smul, hs.ne']
  have h2 : s⁻¹ • (x - x₀) ∈ ball (0 : E d) 1 ↔ x ∈ ball x₀ s := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs, mul_one,
      mem_ball, dist_eq_norm]
  by_cases hx : x ∈ ball x₀ s
  · simp only [indicator_of_mem hx, indicator_of_mem (h2.2 hx), h1]
  · simp only [indicator_of_notMem hx, indicator_of_notMem fun h => hx (h2.1 h)]

lemma integral_inner_const (c : E d) {φ : E d → ℝ} (hφ : IsTestFunction (ball 0 1) φ) :
    ∫ x in ball 0 1, inner ℝ c (gradient φ x) = 0 := by
  have h1 : ∀ i, ∫ x in ball (0 : E d) 1, pd i φ x = 0 := fun i => by
    rw [setIntegral_eq_of_test fun x hx => (hφ.pd i).zero_of_notMem hx]
    have := ibp (f := fun _ => (1 : ℝ)) contDiff_const hφ.univ i
    simp only [one_mul] at this
    rw [this]; simp [pd]
  simp only [inner_eq_sum, gradient_apply]
  rw [integral_finsetSum _ fun i _ => (((hφ.pd i).smooth.continuous.integrable_of_hasCompactSupport
    (hφ.pd i).compact).const_mul (c i)).integrableOn]
  simp [integral_const_mul, h1]

lemma gradient_const_mul_sub_inner {v : E d → ℝ} {x : E d} (hv : DifferentiableAt ℝ v x) (t : ℝ) (c : E d) :
    gradient (fun y => t * (v y - inner ℝ c y)) x = t • (gradient v x - c) := by
  have h1 : HasFDerivAt (fun y : E d => inner ℝ c y) (innerSL ℝ c) x := (innerSL ℝ c).hasFDerivAt
  have h2 := (hv.hasFDerivAt.sub h1).const_mul t
  ext i
  rw [gradient_apply, pd_eq (f := fun y => t * (v y - inner ℝ c y)) h2]
  simp [gradient_apply, pd, EuclideanSpace.inner_single_right]

/-- One step of the excess decay, at unit scale. -/
lemma excess_step (hd : 1 ≤ d) : ∃ C, 1 ≤ C ∧ ∀ (p M η τ : ℝ) (f v : E d → ℝ) (c : E d), 2 < p → p ≤ 3 →
    1 ≤ M → 0 < τ → (p - 2) * (10 * M ^ 3) ≤ η → IsC1Solution p f v →
    (∀ x ∈ ball (0 : E d) 1, ‖gradient v x‖ ≤ M) → ‖c‖ ≤ M → 1 / 2 ≤ ‖c‖ →
    LinfBound (ball 0 1) (τ * η) f → ∫ x in ball 0 1, ‖gradient v x - c‖ ^ 2 ≤ τ ^ 2 →
    ∃ c' : E d, ‖c' - c‖ ≤ C * τ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      ∫ x in ball 0 ρ, ‖gradient v x - c'‖ ^ 2 ≤ τ ^ 2 * (C * (ρ ^ (d + 2) + η ^ 2)) := by
  obtain ⟨C, hC, H⟩ := decay_step hd
  refine ⟨C, hC, fun p M η τ f v c hp hp3 hM hτ hη hv hvM hcM hc2 hf hE => ?_⟩
  have hfin := isFiniteMeasure_ball (d := d) 1
  have hη0 : 0 ≤ η := le_trans (mul_nonneg (by linarith) (by positivity)) hη
  set w : E d → ℝ := fun y => τ⁻¹ * (v y - inner ℝ c y) with hw
  have hw1 : ContDiffOn ℝ 1 w (ball 0 1) :=
    contDiffOn_const.mul (hv.contDiffOn.sub (contDiff_const.inner ℝ contDiff_id).contDiffOn)
  have hgw : ∀ x ∈ ball (0 : E d) 1, gradient w x = τ⁻¹ • (gradient v x - c) := fun x hx =>
    gradient_const_mul_sub_inner (hv.differentiableAt hx) _ _
  have hVc := continuousOn_gradient isOpen_ball hv.contDiffOn
  have hAc : ContinuousOn (fun x => Ap p (gradient v x)) (ball 0 1) :=
    continuousOn_Ap (p := fun _ => p) continuousOn_const hVc fun x _ => by linarith
  set g : E d → E d := fun x => τ⁻¹ • ((Ap p (gradient v x) - gradient v x) - (Ap p c - c)) with hg
  have hgc : ContinuousOn g (ball 0 1) :=
    ((hAc.sub hVc).sub continuousOn_const).const_smul τ⁻¹
  have hwn : ∀ x ∈ ball (0 : E d) 1, ‖gradient w x‖ = τ⁻¹ * ‖gradient v x - c‖ := fun x hx => by
    rw [hgw x hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le)]
  have mV : MemLp (gradient w) 2 (volume.restrict (ball 0 1)) := by
    refine MemLp.of_bound ((continuousOn_gradient isOpen_ball hw1).aestronglyMeasurable
      measurableSet_ball) (τ⁻¹ * (M + M)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [hwn x hx]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (hvM x hx) hcM)
  have q1 : ∀ x ∈ ball (0 : E d) 1, ‖g x‖ ≤ η * ‖gradient w x‖ := by
    intro x hx
    rw [hwn x hx, hg]
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le)]
    have := norm_flux_diff_le hp hp3 hM (hvM x hx) hcM hc2
    calc _ ≤ τ⁻¹ * ((p - 2) * (10 * M ^ 3) * ‖gradient v x - c‖) := by gcongr
      _ ≤ τ⁻¹ * (η * ‖gradient v x - c‖) := by gcongr
      _ = _ := by ring
  have q2 : LinfBound (ball 0 1) η fun x => τ⁻¹ * f x := by
    refine ⟨hf.1.const_mul _, hf.2.mono fun x hx => ?_⟩
    rw [abs_mul, abs_of_pos (inv_pos.2 hτ), inv_mul_le_iff₀ hτ]; exact hx
  have q3 : ∀ φ, IsTestFunction (ball 0 1) φ →
      (∫ x in ball 0 1, inner ℝ (gradient w x + g x) (gradient φ x))
        + ∫ x in ball 0 1, τ⁻¹ * f x * φ x = 0 := by
    intro φ hφ
    have e1 := hv.weak.eq φ hφ
    have e2 := integral_inner_const (Ap p c) hφ
    have i1 : IntegrableOn (fun x => inner ℝ (Ap p (gradient v x)) (gradient φ x)) (ball 0 1) :=
      integrableOn_inner_test' hφ hAc fun x hx => norm_Ap_le (by linarith) hp3 (hvM x hx)
    have i2 : IntegrableOn (fun x => inner ℝ (Ap p c) (gradient φ x)) (ball 0 1) :=
      integrableOn_inner_test' hφ continuousOn_const fun x _ => le_rfl
    have e3 : ∫ x in ball 0 1, inner ℝ (gradient w x + g x) (gradient φ x)
        = τ⁻¹ * ((∫ x in ball 0 1, inner ℝ (Ap p (gradient v x)) (gradient φ x))
          - ∫ x in ball 0 1, inner ℝ (Ap p c) (gradient φ x)) := by
      rw [← integral_sub i1 i2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      have : gradient w x + g x = τ⁻¹ • (Ap p (gradient v x) - Ap p c) := by
        rw [hgw x hx, hg]; module
      simp only [this, real_inner_smul_left, inner_sub_left]
    have e4 : ∫ x in ball 0 1, τ⁻¹ * f x * φ x = τ⁻¹ * ∫ x in ball 0 1, f x * φ x := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have e5 : (∫ x in ball 0 1, inner ℝ (Ap p (gradient v x)) (gradient φ x))
        + ∫ x in ball 0 1, f x * φ x = 0 := e1
    rw [e3, e4, e2]
    linear_combination τ⁻¹ * e5
  have q4 : ∫ x in ball 0 1, ‖gradient w x‖ ^ 2 ≤ 1 := by
    have e : ∫ x in ball 0 1, ‖gradient w x‖ ^ 2 = (τ⁻¹) ^ 2 * ∫ x in ball 0 1, ‖gradient v x - c‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      simp only [hwn x hx, mul_pow]
    rw [e, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]; exact hE
  obtain ⟨c', h1, h2⟩ := H w (fun x => τ⁻¹ * f x) g η hη0 hw1 mV
    (hgc.aestronglyMeasurable measurableSet_ball) q1 q2 q3 q4
  refine ⟨c + τ • c', ?_, fun ρ hρ hρ2 => ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le, mul_comm]; gcongr
  · have h3 := h2 ρ hρ hρ2
    have e : ∫ x in ball 0 ρ, ‖gradient v x - (c + τ • c')‖ ^ 2
        = τ ^ 2 * ∫ x in ball 0 ρ, ‖gradient w x - c'‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      have hx1 := ball_subset_ball (by linarith : ρ ≤ 1) hx
      have : gradient v x - (c + τ • c') = τ • (gradient w x - c') := by
        rw [hgw x hx1, smul_sub, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]; abel
      simp only [this, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
    rw [e]; gcongr

lemma exists_seq {α : Type*} (G : ℕ → α → Prop) (R : ℕ → α → α → Prop) (x₀ : α) (h0 : G 0 x₀)
    (hs : ∀ k x, G k x → ∃ y, G (k + 1) y ∧ R k x y) :
    ∃ x : ℕ → α, x 0 = x₀ ∧ (∀ k, G k (x k)) ∧ ∀ k, R k (x k) (x (k + 1)) := by
  classical
  choose! F hF1 hF2 using hs
  let x : ℕ → α := fun n => Nat.rec x₀ (fun k y => F k y) n
  have hx : ∀ k, G k (x k) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => exact hF1 k _ ih
  exact ⟨x, rfl, hx, fun k => hF2 k _ (hx k)⟩

lemma exists_small_rpow {s K : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ K * r ^ s ≤ ε := by
  have : ContinuousAt (fun r : ℝ => K * r ^ s) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hs.le))
  have h2 := this.tendsto
  simp only [Real.zero_rpow hs.ne', mul_zero] at h2
  obtain ⟨r, h3, h4⟩ := (((h2.eventually (ge_mem_nhds hε)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨r, h4.1, h4.2, h3⟩

lemma norm_sub_sq_le {G : Type*} [NormedAddCommGroup G] (x a b : G) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖x - a‖ ^ 2 + 2 * ‖x - b‖ ^ 2 := by
  have h : ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ := by
    have := norm_sub_le (x - b) (x - a)
    rw [sub_sub_sub_cancel_left] at this; linarith
  calc _ ≤ (‖x - a‖ + ‖x - b‖) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖x - a‖ - ‖x - b‖)]

set_option maxHeartbeats 1000000 in
-- The proof fixes all the constants and then runs the iteration, so it is long.
/-- **Excess decay in the non-critical regime.** -/
lemma excess_noncritical (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hG : GradientEstimate d)
    (K : ℝ) (hK : 1 ≤ K) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (p N : ℝ) (f v : E d → ℝ), 2 < p →
      IsC1Solution p f v → LinfBound (ball 0 1) K v → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
      ‖gradient v 0‖ = 1 → ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
        ∫ y in ball (0 : E d) 1, ‖gradient v (s • y) - gradient v 0‖ ^ 2 ≤ C * (s ^ α) ^ 2 := by
  obtain ⟨CD, hCD, hstep⟩ := excess_step hd
  obtain ⟨p₀, β, Ci, hp₀, hp₃, hβ, hβ1, hCi, hE, -⟩ := interior_estimate hG
  have hvb := vb_pos (d := d)
  have hCD0 : 0 < CD := by linarith
  set M := K * Ci with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hK hCi
  -- the constants
  obtain ⟨ρ, hρ, hρ2, hρC⟩ := exists_small_rpow (K := 2 * CD) (by linarith : 0 < 2 - 2 * α) one_pos
  have hρ1 : ρ < 1 := by linarith
  set q := ρ ^ α with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one hρ.le hρ1 hα
  have hρq : ρ ≤ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hα1.le
  have hqC : CD * ρ ^ 2 ≤ q ^ 2 / 2 := by
    have e : ρ ^ (2 - 2 * α) * q ^ 2 = ρ ^ 2 := by
      rw [hq, ← Real.rpow_natCast (ρ ^ α), ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ,
        ← Real.rpow_natCast ρ]
      congr 1; push_cast; ring
    calc CD * ρ ^ 2 = (2 * CD * ρ ^ (2 - 2 * α)) * q ^ 2 / 2 := by rw [← e]; ring
      _ ≤ 1 * q ^ 2 / 2 := by gcongr
      _ = _ := by ring
  set θ := min 1 ((1 - q) / (2 * CD)) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθC : CD * θ ≤ (1 - q) / 2 := by
    calc CD * θ ≤ CD * ((1 - q) / (2 * CD)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨r₀, hr₀, hr₂, hr₀θ⟩ := exists_small_rpow (K := M * (1 + vb d)) hβ hθ0
  set η := min 1 (q * ρ ^ d / (2 * CD)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hηC : CD * η ^ 2 ≤ ρ ^ d * (q ^ 2 / 2) := by
    have a1 : η ≤ q * ρ ^ d / (2 * CD) := min_le_right _ _
    have a2 : ρ ^ d ≤ 1 := pow_le_one₀ hρ.le hρ1.le
    have a3 : 0 < ρ ^ d := by positivity
    calc CD * η ^ 2 ≤ CD * (q * ρ ^ d / (2 * CD)) ^ 2 := by gcongr
      _ = ρ ^ d * (q ^ 2 / 2) * (ρ ^ d / (2 * CD)) := by field_simp
      _ ≤ ρ ^ d * (q ^ 2 / 2) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  set L := 10 * (M + 1) ^ 3 with hL
  have hL0 : 0 < L := by positivity
  set ε := min (p₀ - 2) (min 1 (min (η / L) (θ * η))) with hεd
  have hε : 0 < ε := lt_min (by linarith) (lt_min one_pos (lt_min (by positivity) (by positivity)))
  set Cb := (ρ ^ d)⁻¹ * (2 + 2 * vb d) * ((r₀ * ρ) ^ α)⁻¹ ^ 2 with hCb
  set Cc := (2 * M) ^ 2 * vb d * (r₀ ^ α)⁻¹ ^ 2 with hCc
  have hCb0 : 0 < Cb := by positivity
  have hCc0 : 0 < Cc := by positivity
  refine ⟨Cb + Cc, ε, by positivity, hε, fun p N f v hp hv hvK hf hsm hv0 s hs hs2 => ?_⟩
  have hN := hf.nonneg
  have s1 := hsm.trans_le (min_le_left _ _)
  have s2 := hsm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have s3 := hsm.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s4 := hsm.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set V := gradient v with hVd
  have hVc : ContinuousOn V (ball 0 1) := continuousOn_gradient isOpen_ball hv.contDiffOn
  -- bounds from Lemma 1
  have hK0 : 0 < K := by linarith
  have hsc : IsC1Solution p (fun y => 1 ^ p / K ^ (p - 1) * f (0 + (1 : ℝ) • y))
      (fun y => K⁻¹ * (v (0 + (1 : ℝ) • y) - 0)) := hv.rescale hp one_pos subset_rfl hK0 0
  have hKp : 1 ≤ K ^ (p - 1) := Real.one_le_rpow hK (by linarith)
  have hest := hE p _ _ hp (by linarith) hsc (by
      simp only [sub_zero]
      refine (hvK.aff one_pos subset_rfl (inv_nonneg.2 hK0.le)).mono ?_
      rw [inv_mul_cancel₀ hK0.ne']) (by
      refine (hf.aff one_pos subset_rfl (by positivity)).mono ?_
      rw [Real.one_rpow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith)
  have h1920 : ball (0 : E d) (19 / 20) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hgr : ∀ y ∈ ball (0 : E d) (19 / 20), V y
      = K • gradient (fun y => K⁻¹ * (v (0 + (1 : ℝ) • y) - 0)) y := fun y hy => by
    rw [gradient_aff (by simpa using hv.differentiableAt (h1920 hy)), smul_smul]
    simp [hK0.ne', hVd]
  have h00 : (0 : E d) ∈ ball (0 : E d) (19 / 20) := mem_ball_self (by norm_num)
  have hVM : ∀ y ∈ ball (0 : E d) (19 / 20), ‖V y‖ ≤ M := fun y hy => by
    rw [hgr y hy, norm_smul, Real.norm_of_nonneg hK0.le, hM]; gcongr; exact hest.bound_gradient y hy
  have hVh : ∀ y ∈ ball (0 : E d) (19 / 20), ‖V y - V 0‖ ≤ M * ‖y‖ ^ β := fun y hy => by
    rw [hgr y hy, hgr 0 h00, ← smul_sub, norm_smul, Real.norm_of_nonneg hK0.le, hM, mul_assoc]
    gcongr; simpa using hest.holder_gradient y hy 0 h00
  have hin : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ y ∈ ball (0 : E d) 1, t • y ∈ ball (0 : E d) (19 / 20) :=
    fun t ht ht2 y hy => by
      rw [mem_ball_zero_iff] at *
      rw [norm_smul, Real.norm_of_nonneg ht.le]; nlinarith
  have hVt : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ContinuousOn (fun y => V (t • y)) (ball 0 1) := fun t ht ht2 =>
    hVc.comp (by fun_prop) fun y hy => h1920 (hin t ht ht2 y hy)
  have hfin := isFiniteMeasure_ball (d := d) 1
  have hint : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ c : E d,
      IntegrableOn (fun y => ‖V (t • y) - c‖ ^ 2) (ball 0 1) := fun t ht ht2 c => by
    refine Integrable.of_bound ((((hVt t ht ht2).sub continuousOn_const).norm.pow 2).aestronglyMeasurable
      measurableSet_ball) ((M + ‖c‖) ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (norm_sub_le _ _).trans (by gcongr; exact hVM _ (hin t ht ht2 y hy))
  have hsmall : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ∫ y in ball (0 : E d) 1, ‖V (t • y) - V 0‖ ^ 2 ≤ (M * t ^ β) ^ 2 * vb d := fun t ht ht2 => by
    calc _ ≤ ∫ y in ball (0 : E d) 1, (M * t ^ β) ^ 2 := by
          refine setIntegral_mono_on (hint t ht ht2 _) (integrable_const _) measurableSet_ball
            fun y hy => ?_
          gcongr
          refine (hVh _ (hin t ht ht2 y hy)).trans ?_
          gcongr
          rw [norm_smul, Real.norm_of_nonneg ht.le]
          exact mul_le_of_le_one_right ht.le (mem_ball_zero_iff.1 hy).le
      _ = _ := by simp [vb, Measure.real, mul_comm]
  have hvolc : ∀ a : ℝ, ∫ _ in ball (0 : E d) 1, a = a * vb d := fun a => by
    simp [vb, Measure.real, mul_comm]
  -- the iteration
  set t : ℕ → ℝ := fun k => r₀ * ρ ^ k with ht
  have ht0 : ∀ k, 0 < t k := fun k => by positivity
  have htr : ∀ k, t k ≤ r₀ := fun k => mul_le_of_le_one_right hr₀.le (pow_le_one₀ hρ.le hρ1.le)
  have ht2 : ∀ k, t k ≤ 1 / 2 := fun k => (htr k).trans hr₂
  have hρqk : ∀ k : ℕ, ρ ^ k ≤ q ^ k := fun k => pow_le_pow_left₀ hρ.le hρq k
  obtain ⟨c, hc0, hcG, hcR⟩ := exists_seq
    (fun k c => ∫ y in ball (0 : E d) 1, ‖V (t k • y) - c‖ ^ 2 ≤ (θ * q ^ k) ^ 2 ∧
      ‖c - V 0‖ ≤ (1 - q ^ k) / 2)
    (fun k c c' => ‖c' - c‖ ≤ CD * (θ * q ^ k)) (V 0) (by
      refine ⟨(hsmall _ (ht0 0) (ht2 0)).trans ?_, by simp⟩
      simp only [ht, pow_zero, mul_one]
      calc (M * r₀ ^ β) ^ 2 * vb d ≤ (M * r₀ ^ β) ^ 2 * (1 + vb d) ^ 2 := by gcongr; nlinarith
        _ = (M * (1 + vb d) * r₀ ^ β) ^ 2 := by ring
        _ ≤ θ ^ 2 := by gcongr) (by
      rintro k c ⟨h1, h2⟩
      have hqk : 0 < q ^ k := by positivity
      have hqk1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hc1 : ‖c‖ ≤ M + 1 := by
        have := norm_sub_norm_le c (V 0); linarith
      have hc2 : 1 / 2 ≤ ‖c‖ := by
        have := norm_sub_norm_le (V 0) c
        rw [norm_sub_rev] at this; linarith
      have hsub : ball (0 : E d) (t k) ⊆ ball 0 1 := ball_subset_ball (by linarith [ht2 k])
      have hv' := hv.rescale hp (ht0 k) hsub (ht0 k) 0
      have hgv : ∀ y ∈ ball (0 : E d) 1, gradient (fun y => (t k)⁻¹ * (v (0 + t k • y) - 0)) y
          = V (t k • y) := fun y hy => by
        rw [gradient_aff (hv.differentiableAt (hsub (mem_ball_affine (ht0 k) hy))),
          div_self (ht0 k).ne', one_smul, zero_add]
      obtain ⟨c', h3, h4⟩ := hstep p (M + 1) η (θ * q ^ k) _ _ c hp (by linarith) (by linarith)
        (by positivity) (by
          have : p - 2 ≤ η / L := by linarith
          rwa [le_div_iff₀ hL0] at this) hv'
        (fun y hy => by rw [hgv y hy]; exact (hVM _ (hin _ (ht0 k) (ht2 k) y hy)).trans (by linarith))
        hc1 hc2 ((hf.aff (ht0 k) hsub (by have := ht0 k; positivity)).mono (by
          have e : t k ^ p / t k ^ (p - 1) = t k := by
            rw [← Real.rpow_sub (ht0 k), sub_sub_cancel, Real.rpow_one]
          rw [e]
          have a1 : t k ≤ q ^ k := by
            calc t k ≤ 1 * ρ ^ k := by simp only [ht]; gcongr; linarith
              _ ≤ q ^ k := by rw [one_mul]; exact hρqk k
          calc t k * N ≤ q ^ k * (θ * η) := by
                gcongr
                linarith
            _ = _ := by ring)) (by
          have e : ∫ y in ball (0 : E d) 1,
                ‖gradient (fun y => (t k)⁻¹ * (v (0 + t k • y) - 0)) y - c‖ ^ 2
              = ∫ y in ball (0 : E d) 1, ‖V (t k • y) - c‖ ^ 2 :=
            setIntegral_congr_fun measurableSet_ball fun y hy => by simp only [hgv y hy]
          rw [e]; exact h1)
      refine ⟨c', ⟨?_, ?_⟩, h3⟩
      · have h5 := h4 ρ hρ hρ2
        have e1 : ∫ x in ball (0 : E d) ρ, ‖gradient (fun y => (t k)⁻¹ * (v (0 + t k • y) - 0)) x - c'‖ ^ 2
            = ∫ x in ball (0 : E d) ρ, ‖V (t k • x) - c'‖ ^ 2 :=
          setIntegral_congr_fun measurableSet_ball fun y hy => by
            simp only [hgv y (ball_subset_ball hρ1.le hy)]
        have e2 := integral_ball_scale (0 : E d) hρ fun x => ‖V (t k • x) - c'‖ ^ 2
        have e3 : ∀ y : E d, t k • (0 + ρ • y) = t (k + 1) • y := fun y => by
          rw [zero_add, smul_smul]; congr 1; simp only [ht]; ring
        simp only [e3] at e2
        rw [e1] at h5
        rw [e2, inv_mul_le_iff₀ (by positivity)]
        refine h5.trans ?_
        have a1 : CD * (ρ ^ (d + 2) + η ^ 2) ≤ ρ ^ d * q ^ 2 := by
          have : CD * ρ ^ (d + 2) ≤ ρ ^ d * (q ^ 2 / 2) := by
            calc CD * ρ ^ (d + 2) = ρ ^ d * (CD * ρ ^ 2) := by ring
              _ ≤ _ := by gcongr
          linarith
        calc _ ≤ (θ * q ^ k) ^ 2 * (ρ ^ d * q ^ 2) := by gcongr
          _ = _ := by ring
      · have h5 : ‖c' - V 0‖ ≤ ‖c' - c‖ + ‖c - V 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h6 : CD * (θ * q ^ k) ≤ (1 - q) / 2 * q ^ k := by rw [← mul_assoc]; gcongr
        have : (1 - q ^ (k + 1)) / 2 = (1 - q) / 2 * q ^ k + (1 - q ^ k) / 2 := by ring
        linarith)
  -- `c k → V 0`
  have hclim : Tendsto (fun k => ‖c k - V 0‖ ^ 2 * vb d) atTop (𝓝 0) := by
    have l1 : Tendsto (fun k => q ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have l2 : Tendsto t atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).const_mul r₀
    have l3 : Tendsto (fun k => t k ^ β) atTop (𝓝 0) := by
      have := l2.rpow_const (Or.inr hβ.le : (0 : ℝ) ≠ 0 ∨ 0 ≤ β)
      rwa [Real.zero_rpow hβ.ne'] at this
    have l4 : Tendsto (fun k => 2 * (θ * q ^ k) ^ 2 + 2 * ((M * t k ^ β) ^ 2 * vb d)) atTop (𝓝 0) := by
      have := (((l1.const_mul θ).pow 2).const_mul 2).add
        (((((l3.const_mul M).pow 2).mul_const (vb d))).const_mul 2)
      simpa using this
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) l4
    rw [← hvolc]
    calc _ ≤ ∫ y in ball (0 : E d) 1, (2 * ‖V (t k • y) - c k‖ ^ 2 + 2 * ‖V (t k • y) - V 0‖ ^ 2) :=
          integral_mono (integrable_const _) (((hint _ (ht0 k) (ht2 k) _).const_mul 2).add
            ((hint _ (ht0 k) (ht2 k) _).const_mul 2)) fun y => norm_sub_sq_le _ _ _
      _ ≤ _ := by
          rw [integral_add ((hint _ (ht0 k) (ht2 k) _).const_mul 2)
            ((hint _ (ht0 k) (ht2 k) _).const_mul 2), integral_const_mul, integral_const_mul]
          have := (hcG k).1
          have := hsmall _ (ht0 k) (ht2 k)
          gcongr
  have hclim' : Tendsto (fun k => ‖c k - V 0‖) atTop (𝓝 0) := by
    have h1 := (hclim.div_const (vb d)).sqrt
    simp only [zero_div, Real.sqrt_zero] at h1
    refine h1.congr fun k => ?_
    rw [mul_div_cancel_right₀ _ hvb.ne', Real.sqrt_sq (norm_nonneg _)]
  have htail : ∀ k j, ‖c (k + j) - c k‖ ≤ (q ^ k - q ^ (k + j)) / 2 := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hcR (k + j)
      have h2 : ‖c (k + (j + 1)) - c k‖ ≤ ‖c (k + j + 1) - c (k + j)‖ + ‖c (k + j) - c k‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h6 : CD * (θ * q ^ (k + j)) ≤ (1 - q) / 2 * q ^ (k + j) := by rw [← mul_assoc]; gcongr
      have : (q ^ k - q ^ (k + (j + 1))) / 2 = (1 - q) / 2 * q ^ (k + j) + (q ^ k - q ^ (k + j)) / 2 := by
        rw [← add_assoc, pow_succ]; ring
      linarith
  have hck : ∀ k, ‖c k - V 0‖ ≤ q ^ k := by
    intro k
    have h1 : Tendsto (fun j => q ^ k + ‖c (j + k) - V 0‖) atTop (𝓝 (q ^ k + 0)) :=
      ((tendsto_add_atTop_iff_nat k).2 hclim').const_add _
    rw [add_zero] at h1
    refine ge_of_tendsto h1 (Eventually.of_forall fun j => ?_)
    have h2 := htail k j
    have h3 : ‖c k - V 0‖ ≤ ‖c k - c (k + j)‖ + ‖c (k + j) - V 0‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (c k) (c (k + j))] at h3
    rw [add_comm j k]
    have : 0 < q ^ (k + j) := by positivity
    have : 0 < q ^ k := by positivity
    linarith
  have hdisc : ∀ k, ∫ y in ball (0 : E d) 1, ‖V (t k • y) - V 0‖ ^ 2 ≤ (2 + 2 * vb d) * (q ^ k) ^ 2 := by
    intro k
    calc _ ≤ ∫ y in ball (0 : E d) 1, (2 * ‖V (t k • y) - c k‖ ^ 2 + 2 * (q ^ k) ^ 2) := by
          refine integral_mono (hint _ (ht0 k) (ht2 k) _) (((hint _ (ht0 k) (ht2 k) _).const_mul 2).add
            (integrable_const _)) fun y => ?_
          have h1 : ‖V (t k • y) - V 0‖ ≤ ‖V (t k • y) - c k‖ + q ^ k :=
            (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by gcongr; exact hck k)
          simp only
          calc _ ≤ (‖V (t k • y) - c k‖ + q ^ k) ^ 2 := by gcongr
            _ ≤ _ := by nlinarith [sq_nonneg (‖V (t k • y) - c k‖ - q ^ k)]
      _ = 2 * (∫ y in ball (0 : E d) 1, ‖V (t k • y) - c k‖ ^ 2) + 2 * (q ^ k) ^ 2 * vb d := by
          rw [integral_add ((hint _ (ht0 k) (ht2 k) _).const_mul 2) (integrable_const _),
            integral_const_mul, hvolc]
      _ ≤ 2 * (θ * q ^ k) ^ 2 + 2 * (q ^ k) ^ 2 * vb d := by gcongr; exact (hcG k).1
      _ ≤ 2 * (1 * q ^ k) ^ 2 + 2 * (q ^ k) ^ 2 * vb d := by gcongr
      _ = _ := by ring
  -- all scales
  have hsα : 0 < s ^ α := by positivity
  rcases le_or_gt s r₀ with hsr | hsr
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hs hr₀)
      ((div_le_one hr₀).2 hsr) hρ hρ1
    have hst : s ≤ t n := by rw [div_le_iff₀ hr₀] at hn2; simp only [ht]; linarith
    have hts : t n * ρ ≤ s := by
      rw [lt_div_iff₀ hr₀] at hn1; simp only [ht]; rw [pow_succ] at hn1; linarith
    have e1 := integral_ball_scale (0 : E d) hs fun x => ‖V x - V 0‖ ^ 2
    have e2 := integral_ball_scale (0 : E d) (ht0 n) fun x => ‖V x - V 0‖ ^ 2
    simp only [zero_add] at e1 e2
    have hii : IntegrableOn (fun x => ‖V x - V 0‖ ^ 2) (ball 0 (t n)) := by
      have hfin' := isFiniteMeasure_ball (d := d) (t n)
      have hs' : ball (0 : E d) (t n) ⊆ ball 0 (19 / 20) := ball_subset_ball (by linarith [ht2 n])
      refine Integrable.of_bound ((((hVc.mono (hs'.trans h1920)).sub
        continuousOn_const).norm.pow 2).aestronglyMeasurable measurableSet_ball) ((M + ‖V 0‖) ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (norm_sub_le _ _).trans (by gcongr; exact hVM _ (hs' hy))
    have e3 : ∫ x in ball (0 : E d) s, ‖V x - V 0‖ ^ 2 ≤ ∫ x in ball (0 : E d) (t n), ‖V x - V 0‖ ^ 2 :=
      setIntegral_mono_set hii (Eventually.of_forall fun x => by positivity)
        (Eventually.of_forall (ball_subset_ball hst))
    have e4 : (s ^ d)⁻¹ ≤ (ρ ^ d)⁻¹ * (t n ^ d)⁻¹ := by
      rw [← mul_inv, ← mul_pow, mul_comm ρ]
      have := ht0 n
      gcongr
    have hqn : q ^ n ≤ ((r₀ * ρ) ^ α)⁻¹ * s ^ α := by
      rw [le_inv_mul_iff₀ (by positivity), hq, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, mul_comm α,
        Real.rpow_mul hρ.le, Real.rpow_natCast, ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hα.le
      refine le_trans (le_of_eq ?_) hts
      simp only [ht]; ring
    calc _ ≤ (ρ ^ d)⁻¹ * (t n ^ d)⁻¹ * ∫ x in ball (0 : E d) (t n), ‖V x - V 0‖ ^ 2 := by
          rw [e1]
          exact mul_le_mul e4 e3 (integral_nonneg fun x => by positivity)
            (by have := ht0 n; positivity)
      _ = (ρ ^ d)⁻¹ * ∫ y in ball (0 : E d) 1, ‖V (t n • y) - V 0‖ ^ 2 := by rw [e2]; ring
      _ ≤ (ρ ^ d)⁻¹ * ((2 + 2 * vb d) * (((r₀ * ρ) ^ α)⁻¹ * s ^ α) ^ 2) := by
          gcongr
          exact (hdisc n).trans (by gcongr)
      _ = Cb * (s ^ α) ^ 2 := by rw [hCb]; ring
      _ ≤ _ := by gcongr; linarith
  · have h1 : 1 ≤ (r₀ ^ α)⁻¹ * s ^ α := by
      rw [le_inv_mul_iff₀ (by positivity), mul_one]
      exact Real.rpow_le_rpow hr₀.le hsr.le hα.le
    calc _ ≤ ∫ y in ball (0 : E d) 1, (2 * M) ^ 2 := by
          refine setIntegral_mono_on (hint s hs hs2 _) (integrable_const _) measurableSet_ball
            fun y hy => ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          linarith [hVM _ (hin s hs hs2 y hy), hVM 0 h00]
      _ = (2 * M) ^ 2 * vb d * 1 := by rw [hvolc, mul_one]
      _ ≤ (2 * M) ^ 2 * vb d * ((r₀ ^ α)⁻¹ * s ^ α) ^ 2 := by gcongr; exact one_le_pow₀ h1
      _ = Cc * (s ^ α) ^ 2 := by rw [hCc]; ring
      _ ≤ _ := by gcongr; linarith

end PimentelRampassoSantos
