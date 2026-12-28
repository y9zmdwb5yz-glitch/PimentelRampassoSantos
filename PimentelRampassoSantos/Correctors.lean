module

public import PimentelRampassoSantos.Stability

@[expose] public section

/-!
# Propositions 2 and 3: small correctors and oscillation control

Proposition 2 is proved by contradiction, with compactness in `C¹` and Proposition 1, as in the paper.
Proposition 3 compares the solution with the Taylor polynomial of a harmonic function.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

lemma norm_fderiv_eq (v : E d → ℝ) (x : E d) : ‖fderiv ℝ v x‖ = ‖gradient v x‖ := by
  unfold gradient; rw [LinearIsometryEquiv.norm_map]

lemma norm_fderiv_sub_eq (v w : E d → ℝ) (x y : E d) :
    ‖fderiv ℝ v x - fderiv ℝ w y‖ = ‖gradient v x - gradient w y‖ := by
  unfold gradient; rw [← map_sub, LinearIsometryEquiv.norm_map]

lemma C1Bound.holderBound {β C : ℝ} {v : E d → ℝ} (h : C1Bound (ball 0 (19 / 20)) β C v) :
    C1HolderBound (ball 0 (9 / 10)) β C v := by
  have hs : closure (ball (0 : E d) (9 / 10)) ⊆ ball 0 (19 / 20) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hs' : ball (0 : E d) (9 / 10) ⊆ ball 0 (19 / 20) := subset_closure.trans hs
  refine ⟨h.contDiffOn.continuousOn.mono hs, h.contDiffOn.mono hs', fun x hx => h.bound x (hs hx),
    fun x hx y hy => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · exact (convex_ball (0 : E d) (19 / 20)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v)
      (fun z hz => (h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz => by rw [norm_fderiv_eq]; exact h.bound_gradient z hz) (hs hy) (hs hx)
  · rw [norm_fderiv_eq]; exact h.bound_gradient x (hs' hx)
  · rw [norm_fderiv_sub_eq]; exact h.holder_gradient x (hs' hx) y (hs' hy)

/-- Pointwise convergence of equi-Hölder functions on a bounded set is uniform. -/
lemma uniform_of_pointwise {G : Type*} [NormedAddCommGroup G] {U : Set (E d)} (hU : Bornology.IsBounded U)
    {g : ℕ → E d → G} {g₀ : E d → G} {C β : ℝ} (hβ : 0 < β)
    (h : ∀ n, ∀ x ∈ U, ∀ y ∈ U, ‖g n x - g n y‖ ≤ C * ‖x - y‖ ^ β)
    (hlim : ∀ x ∈ U, Tendsto (fun n => g n x) atTop (𝓝 (g₀ x))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ U, ‖g n x - g₀ x‖ < ε := by
  have h0 : ∀ x ∈ U, ∀ y ∈ U, ‖g₀ x - g₀ y‖ ≤ C * ‖x - y‖ ^ β := fun x hx y hy =>
    le_of_tendsto ((hlim x hx).sub (hlim y hy)).norm (Eventually.of_forall fun n => h n x hx y hy)
  obtain ⟨t, ht, htε⟩ : ∃ t : ℝ, 0 < t ∧ |C| * t ^ β < ε / 3 := by
    have h1 : ContinuousAt (fun t : ℝ => |C| * t ^ β) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hβ.le))
    have h2 := h1.tendsto
    simp only [Real.zero_rpow hβ.ne', mul_zero] at h2
    have h3 := (h2.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t, a, b⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨t, b, a⟩
  have hsm : ∀ x y : E d, ‖x - y‖ < t → C * ‖x - y‖ ^ β < ε / 3 := fun x y hxy => by
    refine lt_of_le_of_lt ?_ htε
    calc C * ‖x - y‖ ^ β ≤ |C| * ‖x - y‖ ^ β := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr
  obtain ⟨T, hTU, hTf, hT⟩ := Metric.finite_approx_of_totallyBounded
    (hU.isCompact_closure.totallyBounded.subset subset_closure) t ht
  have h1 : ∀ᶠ n in atTop, ∀ y ∈ T, ‖g n y - g₀ y‖ < ε / 3 := by
    rw [hTf.eventually_all]
    intro y hy
    have := (Metric.tendsto_nhds.1 (hlim y (hTU hy))) (ε / 3) (by positivity)
    simpa only [dist_eq_norm] using this
  filter_upwards [h1] with n hn x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hT hx)
  rw [mem_ball, dist_eq_norm] at hxy
  have a1 := (h n x hx y (hTU hy)).trans_lt (hsm x y hxy)
  have a2 := (h0 x hx y (hTU hy)).trans_lt (hsm x y hxy)
  have e : g n x - g₀ x = (g n x - g n y) + (g n y - g₀ y) - (g₀ x - g₀ y) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith [norm_add_le (g n x - g n y) (g n y - g₀ y), hn y hy]

/-- **Proposition 2**, with the harmonic function `h = u + ξ` in evidence. -/
lemma corrector_aux (hd : 1 ≤ d) (hG : GradientEstimate d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
      LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε₀ →
      ∃ h : E d → ℝ, ContDiffOn ℝ 1 h (ball 0 (9 / 10)) ∧ IsWeakPoisson (ball 0 (9 / 10)) 0 h ∧
        IsHarmonicIn (ball 0 (9 / 10)) h ∧
        ∀ x ∈ ball (0 : E d) (9 / 10), |h x - u x| < δ ∧ ‖gradient h x - gradient u x‖ < δ := by
  obtain ⟨p₀, β, C, hp₀, hp₃, hβ, hβ1, hC, hE, -⟩ := interior_estimate hG
  by_contra hcon
  push Not at hcon
  set e : ℕ → ℝ := fun n => (p₀ - 2) * (1 / ((n : ℝ) + 1)) with he
  have he0 : ∀ n, 0 < e n := fun n => mul_pos (by linarith) (by positivity)
  have he1 : ∀ n, e n ≤ p₀ - 2 := fun n => by
    refine mul_le_of_le_one_right (by linarith) ?_
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have helim : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (p₀ - 2)
    rwa [mul_zero] at h
  choose p N f u hp hsol hu hf hs hno using fun n => hcon (e n) (he0 n)
  have hN : ∀ n, 0 ≤ N n := fun n => (hf n).nonneg
  have hb : ∀ n, C1HolderBound (ball 0 (9 / 10)) β C (u n) := fun n =>
    (hE (p n) (f n) (u n) (hp n) (by linarith [hs n, he1 n, hN n]) (hsol n) (hu n)
      ((hf n).mono (by linarith [hs n, he1 n, hp n]))).holderBound
  obtain ⟨φ, w, hφ, hw, hl1, hl2⟩ := exists_subseq_C1 isOpen_ball isBounded_ball hβ (by linarith) hb
  have hgl : ∀ x ∈ ball (0 : E d) (9 / 10),
      Tendsto (fun n => gradient (u (φ n)) x) atTop (𝓝 (gradient w x)) := fun x hx =>
    ((InnerProductSpace.toDual ℝ (E d)).symm.continuous.tendsto _).comp (hl2 x hx)
  have hp2 : Tendsto p atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using helim.const_add 2) (fun n => (hp n).le) fun n => ?_
    simp only; linarith [hs n, hN n]
  have hNl : Tendsto N atTop (𝓝 0) :=
    squeeze_zero hN (fun n => by linarith [hs n, hp n]) helim
  have hweak := stability_core (R := 9 / 10) (B := C) (by norm_num) (fun n => hp (φ n))
    (hp2.comp hφ.tendsto_atTop) (fun n => hsol (φ n))
    (Eventually.of_forall fun n x hx => by rw [← norm_fderiv_eq]; exact (hb (φ n)).bound_deriv x hx)
    hgl (fun n => hf (φ n)) (hNl.comp hφ.tendsto_atTop)
  have hwp := isWeakPoisson_of_gradient isOpen_ball hw.contDiffOn hweak
  have hsolw : Sol (ball (0 : E d) (9 / 10)) 0 w C 0 :=
    ⟨isOpen_ball, measure_ball_lt_top.ne, hw.contDiffOn.continuousOn,
      fun x hx => hw.bound x (subset_closure hx),
      ⟨aestronglyMeasurable_const, Eventually.of_forall fun x => by simp⟩, hwp⟩
  have u1 := uniform_of_pointwise (g := fun n => u (φ n)) (g₀ := w) (C := C) isBounded_ball one_pos
    (fun n x hx y hy => by
      rw [Real.rpow_one]; exact (hb (φ n)).lipschitz x (subset_closure hx) y (subset_closure hy))
    (fun x hx => hl1 x (subset_closure hx)) δ hδ
  have u2 := uniform_of_pointwise (g := fun n => gradient (u (φ n))) (g₀ := gradient w) (C := C)
    isBounded_ball hβ (fun n x hx y hy => by
      rw [← norm_fderiv_sub_eq]; exact (hb (φ n)).holder_deriv x hx y hy) hgl δ hδ
  obtain ⟨n, h1, h2⟩ := (u1.and u2).exists
  obtain ⟨x, hx, hx'⟩ := hno (φ n) w hw.contDiffOn hwp (hsolw.isHarmonicIn hd)
  refine absurd (h2 x hx) (not_lt.2 ?_)
  rw [norm_sub_rev]
  exact hx' (by rw [abs_sub_comm]; exact h1 x hx)

/-- **Proposition 2.** -/
theorem corrector (hd : 1 ≤ d) (hG : GradientEstimate d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
      LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε₀ →
      ∃ ξ : E d → ℝ, ContDiffOn ℝ 1 ξ (ball 0 (9 / 10)) ∧
        (∀ x ∈ ball (0 : E d) (9 / 10), |ξ x| < δ ∧ ‖gradient ξ x‖ < δ) ∧
        IsHarmonicIn (ball 0 (9 / 10)) fun x => u x + ξ x := by
  obtain ⟨ε₀, h0, h⟩ := corrector_aux hd hG δ hδ
  refine ⟨ε₀, h0, fun p N f u hp hs hu hf hε => ?_⟩
  obtain ⟨g, h1, -, h3, h4⟩ := h p N f u hp hs hu hf hε
  have hu1 := hs.contDiffOn.mono (ball_subset_ball (by norm_num : (9 / 10 : ℝ) ≤ 1))
  refine ⟨fun x => g x - u x, h1.sub hu1, fun x hx => ⟨(h4 x hx).1, ?_⟩, by simpa using h3⟩
  rw [gradient_sub_of isOpen_ball h1 hu1 hx]; exact (h4 x hx).2

/-- First-order Taylor expansion of harmonic functions at the origin. -/
lemma harmonic_first_order (hd : 1 ≤ d) : ∃ C, 0 < C ∧ ∀ (h : E d → ℝ) (M : ℝ), 0 ≤ M →
    Sol (ball 0 (1 / 2)) 0 h M 0 → ∀ y ∈ ball (0 : E d) (1 / 4),
      |h y - h 0 - inner ℝ (gradient h 0) y| ≤ C * M * ‖y‖ ^ 2 := by
  obtain ⟨C, hC, H⟩ := harmonic_taylor hd
  refine ⟨2 * C, by positivity, fun h M hM hS => ?_⟩
  obtain ⟨a, b, A, -, -, h1, h2⟩ := H h M hM hS
  have h0 : h 0 = a := by
    have := h2 0 (mem_ball_self (by norm_num))
    simpa [quadPoly, sub_eq_zero] using this
  have hA : ∑ i, ∑ j, |A i j| ≤ C * M := by linarith [abs_nonneg a, norm_nonneg b]
  have key : ∀ y ∈ ball (0 : E d) (1 / 4), |h y - h 0 - inner ℝ b y| ≤ 2 * C * M * ‖y‖ ^ 2 := by
    intro y hy
    have hy' : ‖y‖ < 1 / 4 := mem_ball_zero_iff.1 hy
    have h3 := h2 y hy
    have h4 : |∑ i, ∑ j, A i j * y i * y j| ≤ C * M * ‖y‖ ^ 2 := by
      calc _ ≤ ∑ i, ∑ j, |A i j| * ‖y‖ ^ 2 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_mul, mul_assoc, sq]
            have e : ∀ i, |y i| ≤ ‖y‖ := fun i => by
              rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y i
            gcongr <;> exact e _
        _ = (∑ i, ∑ j, |A i j|) * ‖y‖ ^ 2 := by simp only [Finset.sum_mul]
        _ ≤ _ := by gcongr
    have h5 : C * M * ‖y‖ ^ 3 ≤ C * M * ‖y‖ ^ 2 := by
      have : ‖y‖ ^ 3 ≤ ‖y‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by norm_num)
      gcongr
    have hCM : 0 ≤ C * M * ‖y‖ ^ 2 := by positivity
    rw [quadPoly] at h3
    rw [h0]
    rw [abs_le] at *
    constructor <;> linarith
  have hgr : gradient h 0 = b := by
    refine HasGradientAt.gradient (hasGradientAt_iff_isLittleO.2 ?_)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h6 : Tendsto (fun y : E d => 2 * C * M * ‖y‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun y : E d => 2 * C * M * ‖y‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [ball_mem_nhds (0 : E d) (by norm_num : (0 : ℝ) < 1 / 4),
      h6.eventually (gt_mem_nhds hc)] with y hy hyc
    rw [sub_zero, Real.norm_eq_abs]
    refine (key y hy).trans ?_
    rw [sq, ← mul_assoc]; gcongr
  rw [hgr]; exact key

lemma IsWeakPoisson.mono {U V : Set (E d)} (hUV : U ⊆ V) {h : E d → ℝ} (he : IsWeakPoisson V 0 h) :
    IsWeakPoisson U 0 h := by
  intro φ hφ
  have := he φ ⟨hφ.smooth, hφ.compact, hφ.support.trans hUV⟩
  have z : ∀ x ∉ U, lap φ x = 0 := fun x hx => lap_zero_of_notMem fun h' => hx (hφ.support h')
  rw [setIntegral_eq_of_test fun x hx => by rw [z x fun h' => hx (hUV h'), mul_zero]] at this
  rw [setIntegral_eq_of_test fun x hx => by rw [z x hx, mul_zero], this]
  simp

/-- **Proposition 3**, with `ρ^α ≤ 1/2`, which is used in the iteration. -/
theorem oscillation (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ρ ^ α ≤ 1 / 2 ∧ (GradientEstimate d →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε₀ →
        ∀ x ∈ ball (0 : E d) ρ, |u x - u 0| ≤ ρ ^ (1 + α) + ‖gradient u 0‖ * ρ) := by
  obtain ⟨C, hC, hT⟩ := harmonic_first_order hd
  obtain ⟨ρ, hρ, hρ4, hρα, hρC⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ρ ^ α ≤ 1 / 2 ∧
      4 * C * ρ ^ (1 - α) ≤ 1 := by
    have t1 : ∀ s : ℝ, 0 < s → Tendsto (fun r : ℝ => r ^ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
      have : ContinuousAt (fun r : ℝ => r ^ s) 0 := continuousAt_id.rpow_const (Or.inr hs.le)
      have h2 := this.tendsto
      simp only [Real.zero_rpow hs.ne'] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun r : ℝ => 4 * C * r ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (t1 (1 - α) (by linarith)).const_mul (4 * C)
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := (((t1 α hα).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (t2.eventually (ge_mem_nhds one_pos)) |>.and
      (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
    exact ⟨r, h3.1, h3.2, h1, h2⟩
  refine ⟨ρ, hρ, hρ4, hρα, fun hG => ?_⟩
  set δ : ℝ := ρ ^ (1 + α) / 6 with hδdef
  have hρα' : 0 < ρ ^ (1 + α) := by positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨ε₀, hε, h⟩ := corrector_aux hd hG (min δ 1) (lt_min hδ one_pos)
  refine ⟨ε₀, hε, fun p N f u hp hs hu hf hsm x hx => ?_⟩
  obtain ⟨g, h1, h2, -, h4⟩ := h p N f u hp hs hu hf hsm
  have hxρ : ‖x‖ < ρ := mem_ball_zero_iff.1 hx
  have hs2 : ball (0 : E d) (1 / 2) ⊆ ball 0 (9 / 10) := ball_subset_ball (by norm_num)
  have hS : Sol (ball (0 : E d) (1 / 2)) 0 g 2 0 :=
    ⟨isOpen_ball, measure_ball_lt_top.ne, h1.continuousOn.mono hs2, fun y hy => by
      have a1 := (h4 y (hs2 hy)).1.trans_le (min_le_right _ _)
      have a2 := hu.pointwise hs.contDiffOn.continuousOn y (ball_subset_ball (by norm_num) hy)
      rw [abs_lt] at a1; rw [abs_le] at *; constructor <;> linarith,
      ⟨aestronglyMeasurable_const, Eventually.of_forall fun x => by simp⟩, h2.mono hs2⟩
  have t := hT g 2 (by norm_num) hS x (ball_subset_ball hρ4 hx)
  have b1 := (h4 x (ball_subset_ball (by linarith) hx)).1.trans_le (min_le_left _ _)
  have b0 := h4 0 (mem_ball_self (by norm_num))
  have b2 := b0.1.trans_le (min_le_left _ _)
  have b3 : ‖gradient g 0‖ ≤ ‖gradient u 0‖ + δ := by
    have := norm_sub_norm_le (gradient g 0) (gradient u 0)
    linarith [b0.2.trans_le (min_le_left δ 1)]
  have c1 : |inner ℝ (gradient g 0) x| ≤ ‖gradient u 0‖ * ρ + δ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ (‖gradient u 0‖ + δ) * ρ := by gcongr
      _ ≤ _ := by nlinarith
  have c2 : C * 2 * ‖x‖ ^ 2 ≤ ρ ^ (1 + α) / 2 := by
    have e : ρ ^ (1 - α) * ρ ^ (1 + α) = ρ ^ 2 := by
      rw [← Real.rpow_add hρ, show 1 - α + (1 + α) = (2 : ℕ) by push_cast; ring, Real.rpow_natCast]
    calc C * 2 * ‖x‖ ^ 2 ≤ C * 2 * ρ ^ 2 := by gcongr
      _ = (4 * C * ρ ^ (1 - α)) * ρ ^ (1 + α) / 2 := by rw [← e]; ring
      _ ≤ 1 * ρ ^ (1 + α) / 2 := by gcongr
      _ = _ := by ring
  have hδ6 : 6 * δ = ρ ^ (1 + α) := by rw [hδdef]; ring
  rw [abs_lt] at b1 b2
  rw [abs_le] at *
  constructor <;> linarith

end PimentelRampassoSantos
