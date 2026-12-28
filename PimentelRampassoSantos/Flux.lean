module

public import PimentelRampassoSantos.Tools

@[expose] public section

/-!
# The vector field `|ξ|^{p-2} ξ` for `p` close to `2`

It is close to the identity on bounded sets, and the difference is Lipschitz with a small constant around
vectors that are not small.
-/

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace PimentelRampassoSantos

variable {d : ℕ}

lemma rpow_sub_one_mul_le {t e M : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) (hM : 1 ≤ M) (he : 0 < e) (he1 : e ≤ 1) :
    |t ^ e - 1| * t ≤ e * M ^ 3 := by
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  rcases ht.eq_or_lt with rfl | h0
  · rw [mul_zero]; positivity
  have hte : t ^ e = Real.exp (e * Real.log t) := by rw [Real.rpow_def_of_pos h0, mul_comm]
  rcases le_total 1 t with h1 | h1
  · have a1 : 1 ≤ t ^ e := Real.one_le_rpow h1 he.le
    have a2 : t ^ e ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_le h1 he1
    have a3 : Real.log t ≤ t := (Real.log_le_sub_one_of_pos h0).trans (by linarith)
    have a4 : 0 ≤ Real.log t := Real.log_nonneg h1
    have a5 : t ^ e - 1 ≤ e * Real.log t * t ^ e := by
      have := Real.add_one_le_exp (-(e * Real.log t))
      rw [Real.exp_neg, ← hte] at this
      have h2 : (t ^ e)⁻¹ * t ^ e = 1 := inv_mul_cancel₀ (by positivity)
      nlinarith
    rw [abs_of_nonneg (by linarith)]
    calc (t ^ e - 1) * t ≤ (e * t * t) * t := by
          gcongr
          refine a5.trans ?_
          gcongr
      _ = e * t ^ 3 := by ring
      _ ≤ e * M ^ 3 := by gcongr
  · have a1 : t ^ e ≤ 1 := Real.rpow_le_one ht h1 he.le
    have a2 : 1 - t ^ e ≤ -(e * Real.log t) := by
      have := Real.add_one_le_exp (e * Real.log t)
      rw [← hte] at this; linarith
    have a3 : -Real.log t * t ≤ 1 := by
      have := Real.one_sub_inv_le_log_of_pos h0
      have h2 : t⁻¹ * t = 1 := inv_mul_cancel₀ h0.ne'
      nlinarith
    rw [abs_of_nonpos (by linarith)]
    calc -(t ^ e - 1) * t ≤ -(e * Real.log t) * t := by gcongr; linarith
      _ = e * (-Real.log t * t) := by ring
      _ ≤ e * M ^ 3 := by gcongr; linarith

lemma abs_rpow_sub_rpow_le {s t e M : ℝ} (hs : 1 / 4 ≤ s) (ht : 1 / 4 ≤ t) (hsM : s ≤ M) (htM : t ≤ M)
    (hM : 1 ≤ M) (he : 0 < e) (he1 : e ≤ 1) : |s ^ e - t ^ e| ≤ 4 * e * M * |s - t| := by
  wlog hst : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]; exact this ht hs htM hsM (le_of_not_ge hst)
  have t0 : 0 < t := by linarith
  have h1 : s ^ e = t ^ e * (1 + (s - t) / t) ^ e := by
    rw [← Real.mul_rpow t0.le (by have : 0 ≤ (s - t) / t := div_nonneg (by linarith) t0.le
                                  linarith)]
    congr 1; field_simp; ring
  have h0 : 0 ≤ (s - t) / t := div_nonneg (by linarith) t0.le
  have h2 := rpow_one_add_le_one_add_mul_self (s := (s - t) / t) (by linarith) he.le he1
  have h3 : t ^ e ≤ M := by
    calc t ^ e ≤ M ^ e := Real.rpow_le_rpow t0.le htM he.le
      _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM he1
      _ = M := Real.rpow_one M
  have h4 : (s - t) / t ≤ 4 * (s - t) := by
    rw [div_le_iff₀ t0]; nlinarith
  rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow t0.le hst he.le)), abs_of_nonneg (by linarith : 0 ≤ s - t), h1]
  calc t ^ e * (1 + (s - t) / t) ^ e - t ^ e = t ^ e * ((1 + (s - t) / t) ^ e - 1) := by ring
    _ ≤ M * (e * (4 * (s - t))) := by
        have : 1 ≤ (1 + (s - t) / t) ^ e := Real.one_le_rpow (by linarith) he.le
        refine mul_le_mul h3 ?_ (by linarith) (by linarith)
        have : e * ((s - t) / t) ≤ e * (4 * (s - t)) := by gcongr
        linarith
    _ = _ := by ring

lemma Ap_sub_self (p : ℝ) (ξ : E d) : Ap p ξ - ξ = (‖ξ‖ ^ (p - 2) - 1) • ξ := by
  rw [Ap, sub_smul, one_smul]

lemma norm_Ap_sub_self_le {p M : ℝ} (hp : 2 < p) (hp3 : p ≤ 3) (hM : 1 ≤ M) {ξ : E d} (hξ : ‖ξ‖ ≤ M) :
    ‖Ap p ξ - ξ‖ ≤ (p - 2) * M ^ 3 := by
  rw [Ap_sub_self, norm_smul, Real.norm_eq_abs]
  exact rpow_sub_one_mul_le (norm_nonneg _) hξ hM (by linarith) (by linarith)

/-- Around a vector `b` with `|b| ≥ 1/2`, the field `|ξ|^{p-2} ξ - ξ` is Lipschitz with a small constant. -/
lemma norm_flux_diff_le {p M : ℝ} (hp : 2 < p) (hp3 : p ≤ 3) (hM : 1 ≤ M) {ξ b : E d} (hξ : ‖ξ‖ ≤ M)
    (hb : ‖b‖ ≤ M) (hb2 : 1 / 2 ≤ ‖b‖) :
    ‖(Ap p ξ - ξ) - (Ap p b - b)‖ ≤ (p - 2) * (10 * M ^ 3) * ‖ξ - b‖ := by
  have he : 0 < p - 2 := by linarith
  have he1 : p - 2 ≤ 1 := by linarith
  have hM2 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have h1 : (Ap p ξ - ξ) - (Ap p b - b)
      = (‖b‖ ^ (p - 2) - 1) • (ξ - b) + (‖ξ‖ ^ (p - 2) - ‖b‖ ^ (p - 2)) • ξ := by
    rw [Ap_sub_self, Ap_sub_self]; module
  have h2 : |‖b‖ ^ (p - 2) - 1| ≤ (p - 2) * (2 * M ^ 3) := by
    have := rpow_sub_one_mul_le (norm_nonneg b) hb hM he he1
    have h3 := abs_nonneg (‖b‖ ^ (p - 2) - 1)
    nlinarith
  have h3 : |‖ξ‖ ^ (p - 2) - ‖b‖ ^ (p - 2)| * ‖ξ‖ ≤ (p - 2) * (8 * M ^ 3) * ‖ξ - b‖ := by
    rcases le_or_gt (1 / 4) ‖ξ‖ with h | h
    · calc _ ≤ (4 * (p - 2) * M * |‖ξ‖ - ‖b‖|) * M := by
            gcongr
            exact abs_rpow_sub_rpow_le h (by linarith) hξ hb hM he he1
        _ ≤ (4 * (p - 2) * M * ‖ξ - b‖) * M := by gcongr; exact abs_norm_sub_norm_le _ _
        _ = (p - 2) * (4 * M ^ 2) * ‖ξ - b‖ := by ring
        _ ≤ _ := by gcongr; linarith
    · have h4 : 1 / 4 ≤ ‖ξ - b‖ := by
        have := norm_sub_norm_le b ξ
        rw [norm_sub_rev] at this; linarith
      have h5 := rpow_sub_one_mul_le (norm_nonneg ξ) hξ hM he he1
      have h6 : |‖ξ‖ ^ (p - 2) - ‖b‖ ^ (p - 2)| ≤ |‖ξ‖ ^ (p - 2) - 1| + |‖b‖ ^ (p - 2) - 1| := by
        have := abs_sub (‖ξ‖ ^ (p - 2) - 1) (‖b‖ ^ (p - 2) - 1)
        rwa [sub_sub_sub_cancel_right] at this
      have h7 : 0 ≤ (p - 2) * M ^ 3 := by positivity
      calc _ ≤ (|‖ξ‖ ^ (p - 2) - 1| + |‖b‖ ^ (p - 2) - 1|) * ‖ξ‖ := by gcongr
        _ = |‖ξ‖ ^ (p - 2) - 1| * ‖ξ‖ + |‖b‖ ^ (p - 2) - 1| * ‖ξ‖ := by ring
        _ ≤ (p - 2) * M ^ 3 + (p - 2) * (2 * M ^ 3) * (1 / 4) := by gcongr
        _ ≤ (p - 2) * M ^ 3 * (8 * (1 / 4)) := by linarith
        _ ≤ (p - 2) * M ^ 3 * (8 * ‖ξ - b‖) := by gcongr
        _ = _ := by ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have : |‖b‖ ^ (p - 2) - 1| * ‖ξ - b‖ ≤ (p - 2) * (2 * M ^ 3) * ‖ξ - b‖ := by gcongr
  linarith

end PimentelRampassoSantos
