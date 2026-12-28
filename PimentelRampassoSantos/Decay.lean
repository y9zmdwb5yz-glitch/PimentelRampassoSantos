module

public import PimentelRampassoSantos.Weyl

@[expose] public section

/-!
# Decay of the gradient for perturbations of the Laplace equation

Let `div(Dw + g) = f` in `B₁`, with `|g| ≤ η |Dw|` and `|f| ≤ η`. The gradient `Dw` is split into its
orthogonal projection in `L²` on the closure of the gradients of test functions, which is of order `η`, and
a field with harmonic components. This is the estimate that replaces the reference to "standard results in
elliptic regularity theory" in Section 4.2 of the paper.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

lemma isFiniteMeasure_ball (r : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : E d) r)) :=
  ⟨by simp [measure_ball_lt_top]⟩

lemma norm_le_sum (v : E d) : ‖v‖ ≤ ∑ i, |v i| := by
  have : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : E d) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  nth_rewrite 1 [this]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]; simp

lemma abs_apply_le (v : E d) (i : Fin d) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i

lemma gradient_zero_of_notMem {φ : E d → ℝ} {x : E d} (hx : x ∉ tsupport φ) : gradient φ x = 0 := by
  ext i; rw [gradient_apply, pd_zero_of_notMem hx]; rfl

lemma IsTestFunction.continuous_gradient {U : Set (E d)} {φ : E d → ℝ} (h : IsTestFunction U φ) :
    Continuous (gradient φ) := PimentelRampassoSantos.continuous_gradient (h.smooth.of_le (by simp))

lemma IsTestFunction.compact_gradient {U : Set (E d)} {φ : E d → ℝ} (h : IsTestFunction U φ) :
    HasCompactSupport (gradient φ) :=
  HasCompactSupport.intro h.compact fun _ hx => gradient_zero_of_notMem hx

lemma IsTestFunction.memLp_gradient {U : Set (E d)} {φ : E d → ℝ} (h : IsTestFunction U φ) :
    MemLp (gradient φ) 2 (volume.restrict (ball (0 : E d) 1)) :=
  (h.continuous_gradient.memLp_of_hasCompactSupport h.compact_gradient).restrict _

/-- **Poincaré's inequality** for test functions in the unit ball. -/
lemma poincare (hd : 1 ≤ d) {φ : E d → ℝ} (hφ : IsTestFunction (ball 0 1) φ) :
    ∫ x in ball 0 1, φ x ^ 2 ≤ 4 * ∫ x in ball 0 1, ‖gradient φ x‖ ^ 2 := by
  let i : Fin d := ⟨0, hd⟩
  have hc := hφ.smooth.continuous
  have hci : ContDiff ℝ (⊤ : ℕ∞) fun z : E d => z i := by fun_prop
  have hpc := (hφ.pd i).smooth.continuous
  have h1 := ibp (f := fun x => x i * φ x) (hci.mul hφ.smooth) hφ.univ i
  have h2 : ∀ x, pd i (fun x => x i * φ x) x = φ x + x i * pd i φ x := fun x => by
    have a1 : HasFDerivAt (fun z : E d => z i) (EuclideanSpace.proj i : E d →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt
    rw [pd_eq (f := fun x => x i * φ x) (a1.mul (hφ.smooth.differentiable (by simp) x).hasFDerivAt)]
    simp [pd]; ring
  simp only [h2] at h1
  have i1 : Integrable fun x => x i * φ x * pd i φ x :=
    ((hci.continuous.mul hc).mul hpc).integrable_of_hasCompactSupport (hφ.pd i).compact.mul_left
  have i2 : Integrable fun x => φ x ^ 2 := by
    simp only [sq]; exact (hc.mul hc).integrable_of_hasCompactSupport hφ.compact.mul_left
  have i3 : Integrable fun x => ‖gradient φ x‖ ^ 2 := by
    refine (hφ.continuous_gradient.norm.pow 2).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hφ.compact fun x hx => by simp [gradient_zero_of_notMem hx]
  have h3 : ∫ x, (φ x + x i * pd i φ x) * φ x = (∫ x, φ x ^ 2) + ∫ x, x i * φ x * pd i φ x := by
    rw [← integral_add i2 i1]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [h3] at h1
  have h4 : ∫ x, (1 / 2 * φ x ^ 2 - 2 * ‖gradient φ x‖ ^ 2) ≤ ∫ x, (φ x ^ 2 + 2 * (x i * φ x * pd i φ x)) := by
    refine integral_mono ((i2.const_mul _).sub (i3.const_mul _)) (i2.add (i1.const_mul _)) fun x => ?_
    by_cases hx : x ∈ ball (0 : E d) 1
    · have a1 : |x i| ≤ 1 := (abs_apply_le x i).trans (mem_ball_zero_iff.1 hx).le
      have a2 : |pd i φ x| ≤ ‖gradient φ x‖ := by
        rw [← gradient_apply]; exact abs_apply_le _ i
      have a3 : |x i * pd i φ x| ≤ ‖gradient φ x‖ := by
        rw [abs_mul]; nlinarith [abs_nonneg (x i), abs_nonneg (pd i φ x)]
      have a4 : (x i * pd i φ x) ^ 2 ≤ ‖gradient φ x‖ ^ 2 := by
        rw [← sq_abs]; gcongr
      simp only
      nlinarith [sq_nonneg (φ x + 2 * (x i * pd i φ x))]
    · simp [hφ.zero_of_notMem hx, gradient_zero_of_notMem fun h => hx (hφ.support h)]
  rw [integral_sub (i2.const_mul _) (i3.const_mul _), integral_add i2 (i1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at h4
  rw [setIntegral_eq_of_test fun x hx => by rw [hφ.zero_of_notMem hx]; ring,
    setIntegral_eq_of_test fun x hx => by simp [gradient_zero_of_notMem fun h => hx (hφ.support h)]]
  linarith

lemma source_bound (hd : 1 ≤ d) {φ : E d → ℝ} (hφ : IsTestFunction (ball 0 1) φ) {f : E d → ℝ} {N τ : ℝ}
    (hN : 0 ≤ N) (hf : LinfBound (ball 0 1) N f) (hτ : 0 < τ)
    (h : ∫ x in ball 0 1, ‖gradient φ x‖ ^ 2 ≤ τ ^ 2) :
    |∫ x in ball 0 1, f x * φ x| ≤ N * (vb d + 2) * τ := by
  have hfin := isFiniteMeasure_ball (d := d) 1
  have h1 := poincare hd hφ
  have i2 : Integrable fun x => φ x ^ 2 := by
    simp only [sq]
    exact (hφ.smooth.continuous.mul hφ.smooth.continuous).integrable_of_hasCompactSupport hφ.compact.mul_left
  have hv := vb_pos (d := d)
  calc |∫ x in ball 0 1, f x * φ x| ≤ ∫ x in ball (0 : E d) 1, N * (τ / 2 + (2 * τ)⁻¹ * φ x ^ 2) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (((integrable_const _).add
          (i2.integrableOn.const_mul _)).const_mul _) ?_
        filter_upwards [hf.2] with x hx
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        rw [← sq_abs (φ x)]
        have : (2 * τ)⁻¹ * |φ x| ^ 2 = |φ x| ^ 2 / (2 * τ) := by ring
        rw [this, div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (τ - |φ x|)]
    _ = N * (τ / 2 * vb d + (2 * τ)⁻¹ * ∫ x in ball (0 : E d) 1, φ x ^ 2) := by
        rw [integral_const_mul, integral_add (integrable_const _) (i2.integrableOn.const_mul _),
          integral_const_mul]
        simp [vb, Measure.real, mul_comm]
    _ ≤ N * (τ / 2 * vb d + (2 * τ)⁻¹ * (4 * τ ^ 2)) := by gcongr; linarith
    _ = N * (τ / 2 * vb d + 2 * τ) := by field_simp; ring
    _ ≤ _ := by
        rw [mul_assoc]; gcongr
        nlinarith

/-- Gradients are curl-free, in the form needed for the Laplace equation of each component. -/
lemma curl_free {w ψ : E d → ℝ} (hw : ContDiffOn ℝ 1 w (ball 0 1)) (hψ : IsTestFunction (ball 0 1) ψ)
    (i : Fin d) : ∫ x in ball 0 1, gradient w x i * lap ψ x
      = ∫ x in ball 0 1, inner ℝ (gradient w x) (gradient (pd i ψ) x) := by
  have hc : ∀ j, ContinuousOn (pd j w) (ball 0 1) := fun j =>
    (hw.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).clm_apply continuousOn_const
  have key : ∀ j {χ : E d → ℝ}, IsTestFunction (ball 0 1) χ →
      IntegrableOn (fun x => pd j w x * χ x) (ball 0 1) := fun j _ hχ =>
    integrableOn_mul_test ((hc j).locallyIntegrableOn measurableSet_ball) hχ
  simp only [inner_eq_sum, gradient_apply, lap, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => key i ((hψ.pd j).pd j),
    integral_finsetSum _ fun j _ => key j ((hψ.pd i).pd j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := ibp_on isOpen_ball hw ((hψ.pd j).pd j) i
  have h2 := ibp_on isOpen_ball hw ((hψ.pd i).pd j) j
  have h3 : pd i (pd j (pd j ψ)) = pd j (pd j (pd i ψ)) := by
    funext x
    rw [pd_symm (contDiff_pd hψ.smooth j) i j x]
    congr 1; funext y; exact pd_symm hψ.smooth i j y
  rw [h3] at h1
  linarith

lemma gradient_add_test {U : Set (E d)} {φ ψ : E d → ℝ} (hφ : IsTestFunction U φ)
    (hψ : IsTestFunction U ψ) (x : E d) :
    gradient (fun x => φ x + ψ x) x = gradient φ x + gradient ψ x := by
  ext i
  have := ((hφ.smooth.differentiable (by simp) x).hasFDerivAt.add
    (hψ.smooth.differentiable (by simp) x).hasFDerivAt)
  rw [gradient_apply, pd_eq (f := fun x => φ x + ψ x) this]
  simp [gradient_apply, pd]

lemma gradient_smul_test {U : Set (E d)} {φ : E d → ℝ} (hφ : IsTestFunction U φ) (c : ℝ) (x : E d) :
    gradient (fun x => c * φ x) x = c • gradient φ x := by
  ext i
  rw [gradient_apply, pd_const_mul (hφ.smooth.differentiable (by simp))]
  simp [gradient_apply]

/-- The gradients of test functions, as a subspace of `L²(B₁; ℝᵈ)`. -/
def gradSub (d : ℕ) : Submodule ℝ (Lp (E d) 2 (volume.restrict (ball (0 : E d) 1))) where
  carrier := {z | ∃ φ, IsTestFunction (ball 0 1) φ ∧ z =ᵐ[volume.restrict (ball (0 : E d) 1)] gradient φ}
  add_mem' := by
    rintro a b ⟨φ, hφ, ha⟩ ⟨ψ, hψ, hb⟩
    refine ⟨fun x => φ x + ψ x, ⟨hφ.smooth.add hψ.smooth, hφ.compact.add hψ.compact,
      (tsupport_add φ ψ).trans (union_subset hφ.support hψ.support)⟩, ?_⟩
    filter_upwards [Lp.coeFn_add a b, ha, hb] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, gradient_add_test hφ hψ]
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩, ?_⟩
    filter_upwards [Lp.coeFn_zero (E d) 2 (volume.restrict (ball (0 : E d) 1))] with x h1
    rw [h1]; ext i; simp
  smul_mem' := by
    rintro c a ⟨φ, hφ, ha⟩
    refine ⟨fun x => c * φ x, ⟨contDiff_const.mul hφ.smooth, hφ.compact.mul_left,
      (tsupport_mul_subset_right (f := fun _ => c) (g := φ)).trans hφ.support⟩, ?_⟩
    filter_upwards [Lp.coeFn_smul c a, ha] with x h1 h2
    rw [h1, Pi.smul_apply, h2, gradient_smul_test hφ]

lemma inner_toLp {F G : E d → E d} (hF : MemLp F 2 (volume.restrict (ball (0 : E d) 1)))
    (hG : MemLp G 2 (volume.restrict (ball (0 : E d) 1))) :
    inner ℝ (hF.toLp F) (hG.toLp G) = ∫ x in ball 0 1, inner ℝ (F x) (G x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x h1 h2
  rw [h1, h2]

lemma norm_sq_Lp (z : Lp (E d) 2 (volume.restrict (ball (0 : E d) 1))) :
    ‖z‖ ^ 2 = ∫ x in ball 0 1, ‖z x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma integrable_norm_sq {F : E d → E d} (hF : MemLp F 2 (volume.restrict (ball (0 : E d) 1))) :
    IntegrableOn (fun x => ‖F x‖ ^ 2) (ball 0 1) := by
  have h := hF.integrable_norm_pow (by simp)
  simpa [IntegrableOn] using h

lemma integrableOn_inner_test' {φ : E d → ℝ} (hφ : IsTestFunction (ball 0 1) φ) {W : E d → E d} {B : ℝ}
    (hW : ContinuousOn W (ball 0 1)) (hB : ∀ x ∈ ball (0 : E d) 1, ‖W x‖ ≤ B) :
    IntegrableOn (fun x => inner ℝ (W x) (gradient φ x)) (ball 0 1) := by
  have := isFiniteMeasure_ball (d := d) 1
  obtain ⟨C, hC⟩ := exists_gradient_bound hφ
  refine Integrable.of_bound ((hW.aestronglyMeasurable measurableSet_ball).inner
    hφ.continuous_gradient.aestronglyMeasurable) (B * C) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul (hB x hx) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hB x hx))

/-- **The decay step.** -/
lemma decay_step (hd : 1 ≤ d) : ∃ C, 1 ≤ C ∧ ∀ (w f : E d → ℝ) (g : E d → E d) (η : ℝ), 0 ≤ η →
    ContDiffOn ℝ 1 w (ball 0 1) → MemLp (gradient w) 2 (volume.restrict (ball 0 1)) →
    AEStronglyMeasurable g (volume.restrict (ball 0 1)) →
    (∀ x ∈ ball (0 : E d) 1, ‖g x‖ ≤ η * ‖gradient w x‖) → LinfBound (ball 0 1) η f →
    (∀ φ, IsTestFunction (ball 0 1) φ → (∫ x in ball 0 1, inner ℝ (gradient w x + g x) (gradient φ x))
      + ∫ x in ball 0 1, f x * φ x = 0) →
    ∫ x in ball 0 1, ‖gradient w x‖ ^ 2 ≤ 1 →
    ∃ c : E d, ‖c‖ ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      ∫ x in ball 0 ρ, ‖gradient w x - c‖ ^ 2 ≤ C * (ρ ^ (d + 2) + η ^ 2) := by
  obtain ⟨C0, hC0, hweyl⟩ := weyl_estimate hd
  have hv := vb_pos (d := d)
  set B : ℝ := d * (C0 * (vb d + 1)) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨1 + B + 2 * (vb d + 3) ^ 2 + 2 * B ^ 2 * vb d, by
    have : 0 ≤ 2 * (vb d + 3) ^ 2 + 2 * B ^ 2 * vb d := by positivity
    linarith, fun w f g η hη hw mV hgm hg hf heq hV1 => ?_⟩
  have hfin := isFiniteMeasure_ball (d := d) 1
  have mg : MemLp g 2 (volume.restrict (ball 0 1)) := by
    refine MemLp.of_le_mul (c := η) mV hgm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using hg x hx
  set V := mV.toLp _ with hVdef
  set G := mg.toLp _ with hGdef
  have nV : ‖V‖ ≤ 1 := by
    have : ‖V‖ ^ 2 ≤ 1 := by
      rw [norm_sq_Lp, integral_congr_ae (g := fun x => ‖gradient w x‖ ^ 2)
        (mV.coeFn_toLp.mono fun x hx => by simp only [hVdef, hx])]
      exact hV1
    nlinarith [norm_nonneg V]
  have nG : ‖G‖ ≤ η := by
    have : ‖G‖ ^ 2 ≤ η ^ 2 := by
      rw [norm_sq_Lp, integral_congr_ae (g := fun x => ‖g x‖ ^ 2)
        (mg.coeFn_toLp.mono fun x hx => by simp only [hGdef, hx])]
      calc _ ≤ ∫ x in ball (0 : E d) 1, η ^ 2 * ‖gradient w x‖ ^ 2 := by
            refine setIntegral_mono_on (integrable_norm_sq mg) ((integrable_norm_sq mV).const_mul _)
              measurableSet_ball fun x hx => ?_
            rw [← mul_pow]; gcongr; exact hg x hx
        _ ≤ η ^ 2 * 1 := by rw [integral_const_mul]; gcongr
        _ = η ^ 2 := mul_one _
    exact le_of_sq_le_sq this hη
  -- the orthogonal decomposition
  set K := (gradSub d).topologicalClosure with hK
  have hKc : IsClosed (K : Set (Lp (E d) 2 (volume.restrict (ball (0 : E d) 1)))) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hKc.completeSpace_coe
  obtain ⟨P, hP, H, hH, hVPH⟩ := K.exists_add_mem_mem_orthogonal V
  have hHo : ∀ z ∈ K, inner ℝ H z = 0 := fun z hz => by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal K H).1 hH z hz
  -- closed conditions pass to `K`
  have hcl : ∀ {T : Set (Lp (E d) 2 (volume.restrict (ball (0 : E d) 1)))}, IsClosed T →
      (∀ z ∈ gradSub d, z ∈ T) → ∀ z ∈ K, z ∈ T := fun hT h z hz =>
    closure_minimal h hT (by rw [hK] at hz; exact hz)
  -- the projection is small
  have b1 : ∀ z ∈ K, |inner ℝ (V + G) z| ≤ η * (vb d + 2) * ‖z‖ := by
    refine hcl (T := {z | |inner ℝ (V + G) z| ≤ η * (vb d + 2) * ‖z‖})
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    rintro z ⟨φ, hφ, hz⟩
    have hz' : z = hφ.memLp_gradient.toLp _ := Lp.ext (hz.trans hφ.memLp_gradient.coeFn_toLp.symm)
    have e1 : inner ℝ (V + G) z = -∫ x in ball 0 1, f x * φ x := by
      have h1 := heq φ hφ
      have h2 : V + G = (mV.add mg).toLp _ := (MemLp.toLp_add mV mg).symm
      rw [h2, hz', inner_toLp]
      exact eq_neg_of_add_eq_zero_left h1
    have e2 : ‖z‖ ^ 2 = ∫ x in ball 0 1, ‖gradient φ x‖ ^ 2 := by
      rw [norm_sq_Lp]; exact integral_congr_ae (hz.mono fun x hx => by simp only [hx])
    simp only [mem_ofPred_eq]
    rw [e1, abs_neg]
    have h3 : ∀ τ, ‖z‖ < τ → |∫ x in ball 0 1, f x * φ x| ≤ η * (vb d + 2) * τ := fun τ hτ => by
      refine source_bound hd hφ hη hf ((norm_nonneg z).trans_lt hτ) ?_
      rw [← e2]; gcongr
    have h4 : Tendsto (fun τ => η * (vb d + 2) * τ) (𝓝[>] ‖z‖) (𝓝 (η * (vb d + 2) * ‖z‖)) :=
      ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h4 (by filter_upwards [self_mem_nhdsWithin] with τ hτ using h3 τ hτ)
  have nP : ‖P‖ ≤ η * (vb d + 3) := by
    have e1 : ‖P‖ ^ 2 = inner ℝ (V + G) P - inner ℝ G P := by
      rw [inner_add_left, add_sub_cancel_right, hVPH, inner_add_left, hHo P hP, add_zero,
        real_inner_self_eq_norm_sq]
    have e2 := (le_abs_self _).trans (b1 P hP)
    have e3 := (abs_le.1 (abs_real_inner_le_norm G P)).1
    have e4 : ‖G‖ * ‖P‖ ≤ η * ‖P‖ := by gcongr
    by_contra hcon
    push Not at hcon
    have : 0 < ‖P‖ := lt_of_le_of_lt (by positivity) hcon
    nlinarith
  have nH : ‖H‖ ≤ 1 := by
    have e1 : ‖H‖ ^ 2 = inner ℝ V H := by
      rw [hVPH, inner_add_left, real_inner_comm, hHo P hP, zero_add, real_inner_self_eq_norm_sq]
    have e2 := real_inner_le_norm V H
    by_contra hcon
    push Not at hcon
    nlinarith [norm_nonneg H]
  -- the components of `H` are harmonic
  have mH := Lp.memLp H
  have iH : ∀ i, IntegrableOn (fun x => H x i) (ball 0 1) := fun i =>
    ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).integrable_comp (mH.integrable one_le_two))
  have hharm : ∀ i, IsWeakPoisson (ball 0 1) 0 fun x => H x i := by
    intro i ψ hψ
    have cl : Continuous fun x => lap ψ x • (EuclideanSpace.single i (1 : ℝ) : E d) :=
      (contDiff_lap hψ.smooth).continuous.smul continuous_const
    have mA : MemLp (fun x => lap ψ x • (EuclideanSpace.single i (1 : ℝ) : E d)) 2
        (volume.restrict (ball 0 1)) :=
      (cl.memLp_of_hasCompactSupport (HasCompactSupport.intro hψ.compact fun x hx => by
        rw [lap_zero_of_notMem hx, zero_smul])).restrict _
    have mD := (hψ.pd i).memLp_gradient
    have hin : ∀ z : E d, ∀ x, inner ℝ z (lap ψ x • (EuclideanSpace.single i (1 : ℝ) : E d)) = z i * lap ψ x :=
      fun z x => by rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
    have c1 : inner ℝ V (mA.toLp _) = inner ℝ V (mD.toLp _) := by
      rw [hVdef, inner_toLp, inner_toLp]; simp only [hin]; exact curl_free hw hψ i
    have c2 : ∀ z ∈ K, inner ℝ z (mA.toLp _) = inner ℝ z (mD.toLp _) := by
      refine hcl (T := {z | inner ℝ z (mA.toLp _) = inner ℝ z (mD.toLp _)})
        (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      rintro z ⟨φ, hφ, hz⟩
      have hz' : z = hφ.memLp_gradient.toLp _ := Lp.ext (hz.trans hφ.memLp_gradient.coeFn_toLp.symm)
      simp only [mem_ofPred_eq]
      rw [hz', inner_toLp, inner_toLp]; simp only [hin]
      exact curl_free (hφ.smooth.of_le (by simp)).contDiffOn hψ i
    have c3 : mD.toLp _ ∈ K := Submodule.le_topologicalClosure _ ⟨pd i ψ, hψ.pd i, mD.coeFn_toLp⟩
    have c4 : inner ℝ H (mA.toLp _) = 0 := by
      have hHV : H = V - P := by rw [hVPH]; abel
      have := hHo _ c3
      rw [hHV, inner_sub_left] at this ⊢
      rw [c1, c2 P hP]; exact this
    rw [L2.inner_def] at c4
    have c5 : ∫ x in ball 0 1, H x i * lap ψ x = 0 := by
      rw [← c4]
      refine integral_congr_ae ?_
      filter_upwards [mA.coeFn_toLp] with x hx
      rw [hx, hin]
    simp [c5]
  have hL1 : ∀ i, ∫ x in ball 0 1, |H x i| ≤ vb d + 1 := fun i => by
    have i1 := integrable_norm_sq mH
    calc _ ≤ ∫ x in ball (0 : E d) 1, (1 + ‖H x‖ ^ 2) := by
          refine integral_mono (iH i).abs ((integrable_const _).add i1) fun x => ?_
          have : |H x i| ≤ ‖H x‖ := abs_apply_le _ i
          simp only; nlinarith [sq_nonneg (‖H x‖ - 1)]
      _ = vb d + ‖H‖ ^ 2 := by
          rw [integral_add (integrable_const _) i1, norm_sq_Lp]; simp [vb, Measure.real]
      _ ≤ _ := by nlinarith [norm_nonneg H]
  choose c hc1 hc2 using fun i => hweyl _ (iH i) (hharm i)
  have hc1' : ∀ i, |c i| ≤ C0 * (vb d + 1) := fun i => (hc1 i).trans (by gcongr; exact hL1 i)
  refine ⟨WithLp.toLp 2 c, ?_, fun ρ hρ hρ2 => ?_⟩
  · refine (norm_le_sum _).trans ((Finset.sum_le_sum fun i _ => hc1' i).trans ?_)
    have : 0 ≤ 2 * (vb d + 3) ^ 2 + 2 * B ^ 2 * vb d := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · have hsub : ball (0 : E d) ρ ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hsub2 : ball (0 : E d) ρ ⊆ ball 0 (1 / 2) := ball_subset_ball hρ2
    have hfinρ := isFiniteMeasure_ball (d := d) ρ
    have mP := Lp.memLp P
    have hHc : ∀ᵐ x ∂(volume.restrict (ball (0 : E d) ρ)), ‖H x - WithLp.toLp 2 c‖ ≤ B * ρ := by
      have h1 : ∀ᵐ x ∂(volume.restrict (ball (0 : E d) ρ)), ∀ i,
          |H x i - c i| ≤ C0 * (∫ x in ball 0 1, |H x i|) * ‖x‖ :=
        ae_all_iff.2 fun i => ae_restrict_of_ae_restrict_of_subset hsub2 (hc2 i)
      filter_upwards [h1, ae_restrict_mem measurableSet_ball] with x hx hxb
      have hxρ : ‖x‖ ≤ ρ := (mem_ball_zero_iff.1 hxb).le
      refine (norm_le_sum _).trans ((Finset.sum_le_sum (g := fun _ => C0 * (vb d + 1) * ρ) fun i _ => ?_).trans ?_)
      · refine (hx i).trans ?_
        gcongr; exact hL1 i
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hB]; linarith
    have hdec : ∀ᵐ x ∂(volume.restrict (ball (0 : E d) ρ)), gradient w x = P x + H x := by
      refine ae_restrict_of_ae_restrict_of_subset hsub ?_
      filter_upwards [mV.coeFn_toLp, Lp.coeFn_add P H] with x h1 h2
      rw [← h1, ← hVdef, hVPH, h2]; rfl
    have iP : IntegrableOn (fun x => ‖P x‖ ^ 2) (ball 0 ρ) := (integrable_norm_sq mP).mono_set hsub
    have hvol : volume.real (ball (0 : E d) ρ) = ρ ^ d * vb d := volume_real_ball 0 hρ
    calc ∫ x in ball 0 ρ, ‖gradient w x - WithLp.toLp 2 c‖ ^ 2
        ≤ ∫ x in ball (0 : E d) ρ, (2 * ‖P x‖ ^ 2 + 2 * (B * ρ) ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
            ((iP.const_mul 2).add (integrable_const _)) ?_
          filter_upwards [hHc, hdec] with x h1 h2
          have h3 : ‖gradient w x - WithLp.toLp 2 c‖ ≤ ‖P x‖ + B * ρ := by
            rw [h2, add_sub_assoc]; exact (norm_add_le _ _).trans (by gcongr)
          calc _ ≤ (‖P x‖ + B * ρ) ^ 2 := by gcongr
            _ ≤ _ := by nlinarith [sq_nonneg (‖P x‖ - B * ρ)]
      _ = 2 * (∫ x in ball (0 : E d) ρ, ‖P x‖ ^ 2) + 2 * (B * ρ) ^ 2 * (ρ ^ d * vb d) := by
          rw [integral_add (iP.const_mul 2) (integrable_const _), integral_const_mul, setIntegral_const,
            hvol, smul_eq_mul]; ring
      _ ≤ 2 * (η * (vb d + 3)) ^ 2 + 2 * (B * ρ) ^ 2 * (ρ ^ d * vb d) := by
          gcongr
          calc _ ≤ ∫ x in ball (0 : E d) 1, ‖P x‖ ^ 2 :=
                setIntegral_mono_set (integrable_norm_sq mP) (Eventually.of_forall fun x => by positivity)
                  (Eventually.of_forall hsub)
            _ = ‖P‖ ^ 2 := (norm_sq_Lp P).symm
            _ ≤ _ := by gcongr
      _ = 2 * (vb d + 3) ^ 2 * η ^ 2 + 2 * B ^ 2 * vb d * ρ ^ (d + 2) := by ring
      _ ≤ _ := by
          have a1 : 0 ≤ 2 * (vb d + 3) ^ 2 := by positivity
          have a2 : 0 ≤ 2 * B ^ 2 * vb d := by positivity
          have a3 : 0 ≤ ρ ^ (d + 2) := by positivity
          have a4 : 0 ≤ η ^ 2 := by positivity
          nlinarith [mul_nonneg a1 a3, mul_nonneg a2 a4, mul_nonneg hB0 a3, mul_nonneg hB0 a4]

end PimentelRampassoSantos
