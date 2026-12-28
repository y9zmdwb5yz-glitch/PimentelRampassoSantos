module

public import PimentelRampassoSantos

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

Each statement is proved by the corresponding theorem of the library `PimentelRampassoSantos`.
-/

open Set Filter Topology MeasureTheory Metric

namespace PimentelRampassoSantos

/-- **Proposition 1** See `Challenge.lean` for the full account. -/
theorem proposition_1_stability {d : ℕ} {p δ : ℕ → ℝ} {f u : ℕ → E d → ℝ} {uInf : E d → ℝ}
    (hp : ∀ n, 2 < p n) (hp2 : Tendsto p atTop (𝓝 2)) (hu : ∀ n, IsC1Solution (p n) (f n) (u n))
    (hf : ∀ n, LinfBound (ball 0 1) (δ n) (f n)) (hδ : Tendsto δ atTop (𝓝 0))
    (huInf : ContDiffOn ℝ 1 uInf (ball 0 1))
    (hconv : TendstoLocallyUniformlyOn (fun n => gradient (u n)) (gradient uInf) atTop (ball 0 1)) :
    ∀ φ : E d → ℝ, IsTestFunction (ball 0 (9 / 10)) φ →
      ∫ x in ball 0 (9 / 10), inner ℝ (gradient uInf x) (gradient φ x) = 0 :=
  stability hp hp2 hu hf hδ huInf hconv

/-- **Proposition 2** See `Challenge.lean` for the full account. -/
theorem proposition_2_small_correctors {d : ℕ} (hd : 1 ≤ d) (hG : GradientEstimate d) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∃ ξ : E d → ℝ, ContDiffOn ℝ 1 ξ (ball 0 (9 / 10)) ∧
          (∀ x ∈ ball (0 : E d) (9 / 10), |ξ x| < δ ∧ ‖gradient ξ x‖ < δ) ∧
          IsHarmonicIn (ball 0 (9 / 10)) fun x => u x + ξ x :=
  corrector hd hG δ hδ

/-- **Proposition 3** See `Challenge.lean` for the full account. -/
theorem proposition_3_oscillation {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ (GradientEstimate d → ∃ ε : ℝ, 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ x ∈ ball (0 : E d) ρ, |u x - u 0| ≤ ρ ^ (1 + α) + ‖gradient u 0‖ * ρ) :=
  let ⟨ρ, h0, h1, _, h⟩ := oscillation hd hα hα1
  ⟨ρ, h0, h1, h⟩

/-- **Proposition 4** See `Challenge.lean` for the full account. -/
theorem proposition_4_gradient_dependent {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ (GradientEstimate d → ∃ ε : ℝ, 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ ball (0 : E d) r,
          |u x - u 0| ≤ C * r ^ (1 + α) * (1 + ‖gradient u 0‖ * r ^ (-α))) :=
  oscillation_scales' hd hα hα1

/-- **Proposition 5** See `Challenge.lean` for the full account. -/
theorem proposition_5_critical {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ (GradientEstimate d → ∃ ε : ℝ, 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ‖gradient u 0‖ ≤ r ^ α → ∀ x ∈ ball (0 : E d) r,
          |u x - u 0| ≤ C * r ^ (1 + α)) :=
  let ⟨C, h0, h⟩ := oscillation_critical hd hα hα1
  ⟨C, one_pos.trans_le h0, fun hG => let ⟨ε, h1, _, h2⟩ := h hG
    ⟨ε, h1, h2⟩⟩

/-- **Theorem 1, normalized form.** See `Challenge.lean` for the full account. -/
theorem theorem_1_normalized {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hG : GradientEstimate d) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        C1Bound (ball 0 (1 / 2)) α C u :=
  let ⟨C, ε, h0, h1, h⟩ := main_normalized hd hα hα1 hG
  ⟨C, ε, one_pos.trans_le h0, h1, h⟩

/-- **Theorem 1.** See `Challenge.lean` for the full account. -/
theorem theorem_1 {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hG : GradientEstimate d) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (p M N : ℝ) (f u : E d → ℝ) (Du : E d → E d), 2 < p → p - 2 < ε →
      IsWeakSolution p f u Du → LinfBound (ball 0 1) M u → LinfBound (ball 0 1) N f →
      ∃ w : E d → ℝ, u =ᵐ[volume.restrict (ball 0 1)] w ∧ IsC1Solution p f w ∧
        C1Bound (ball 0 (1 / 2)) α (C * (M + N ^ (1 / (p - 1)))) w :=
  main hd hα hα1 hG

end PimentelRampassoSantos
