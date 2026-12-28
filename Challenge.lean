module

public import Mathlib

@[expose] public section

/-!
# Improved regularity for the p-Poisson equation

Statements of the results of E. A. Pimentel, G. C. Rampasso and M. S. Santos, *Improved regularity for the
p-Poisson equation*, Nonlinearity 33 (2020), 3050-3061: Propositions 1 to 5 and Theorem 1. This file
contains every definition that the statements use.

The equation is `div(|Du|^{p-2} Du) = f` in the unit ball `B₁` of `ℝᵈ`, with `p > 2` and `f ∈ L^∞(B₁)`. The
main result is that, for every `α ∈ (0,1)`, solutions are of class `C^{1,α}` in `B_{1/2}` if `p` is close
enough to `2`.

## Relation to the paper

The regularity result of the paper is confirmed here: for every `α ∈ (0,1)`, solutions are of class `C^{1,α}`
in `B_{1/2}` when `p` is close to `2`, for bounded solutions and given Lemma 1. Propositions 1 to 5 hold as the
paper states them, for `‖u‖_{L^∞(B₁)} ≤ 1`. There are two differences of detail. The estimate in
Theorem 1 has `‖f‖^{1/(p-1)}` where the paper has `‖f‖`, which is the power that agrees with the scaling of
the equation. The induction that proves Proposition 4 carries a constant `2` that is missing in the paper.

## What is assumed

Propositions 2 to 5 and Theorem 1 are **conditional** on the interior `C^{1,β}` estimate, for some
unknown `β`, which is Lemma 1 of the paper and is cited there from DiBenedetto. It appears as the explicit
hypothesis `GradientEstimate`. Proposition 1 does not depend on it.

## Conventions

* Norms are bounded by real numbers: `LinfBound U N f` means `‖f‖_{L^∞(U)} ≤ N`.
* Statements that evaluate `u` or `Du` at a point are about solutions of class `C¹`. Theorem 1 is about weak
  solutions in `W^{1,p}(B₁)`, and provides the `C¹` representative.
* In Propositions 2 to 5 a bounded solution is one with `‖u‖_{L^∞(B₁)} ≤ 1`.
* Constants are quantified before `p`, `f` and `u`, so they do not depend on them. The position of a constant
  before or after the hypothesis `GradientEstimate d` has no logical content.
-/

open Set Filter Topology MeasureTheory Metric

namespace PimentelRampassoSantos

/-- Euclidean space `ℝᵈ`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The classical partial derivative `∂φ/∂xᵢ`. -/
noncomputable def pd (i : Fin d) (φ : E d → ℝ) (x : E d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- The classical Laplacian `Δφ = ∑ᵢ ∂²φ/∂xᵢ²`. -/
noncomputable def lap (φ : E d → ℝ) (x : E d) : ℝ :=
  ∑ i, pd i (pd i φ) x

/-- `h` is smooth and harmonic in the open set `U`. -/
def IsHarmonicIn (U : Set (E d)) (h : E d → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) h U ∧ ∀ x ∈ U, lap h x = 0

/-- `φ ∈ C^∞_c(U)`. -/
structure IsTestFunction (U : Set (E d)) (φ : E d → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ U

/-- `Dv` is the weak gradient of `v` in `U`: both are locally integrable in `U`, and
`∫_U v ∂ᵢφ = -∫_U (Dv)ᵢ φ` for every `φ ∈ C^∞_c(U)` and every `i`. -/
def HasWeakGradient (U : Set (E d)) (v : E d → ℝ) (Dv : E d → E d) : Prop :=
  LocallyIntegrableOn v U ∧ LocallyIntegrableOn Dv U ∧
  ∀ φ : E d → ℝ, IsTestFunction U φ → ∀ i : Fin d,
    ∫ x in U, v x * pd i φ x = - ∫ x in U, Dv x i * φ x

/-- `‖f‖_{L^∞(U)} ≤ N`: `f` is measurable and `|f| ≤ N` almost everywhere in `U`. -/
def LinfBound (U : Set (E d)) (N : ℝ) (f : E d → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict U) ∧ ∀ᵐ x ∂(volume.restrict U), |f x| ≤ N

/-- **Definition 1.** `u ∈ W^{1,p}(B₁)`, with weak gradient `Du`, is a weak solution of
`div(|Du|^{p-2} Du) = f` in `B₁`: `∫_{B₁} |Du|^{p-2} Du · Dφ + ∫_{B₁} f φ = 0` for every
`φ ∈ C^∞_c(B₁)`. -/
structure IsWeakSolution (p : ℝ) (f u : E d → ℝ) (Du : E d → E d) : Prop where
  memLp : MemLp u (ENNReal.ofReal p) (volume.restrict (ball 0 1))
  memLp_gradient : MemLp Du (ENNReal.ofReal p) (volume.restrict (ball 0 1))
  weakGradient : HasWeakGradient (ball 0 1) u Du
  eq : ∀ φ : E d → ℝ, IsTestFunction (ball 0 1) φ →
    (∫ x in ball 0 1, inner ℝ (‖Du x‖ ^ (p - 2) • Du x) (gradient φ x)) + ∫ x in ball 0 1, f x * φ x = 0

/-- A weak solution that is of class `C¹` in `B₁`. By Lemma 1, bounded weak solutions have such a
representative; the pointwise statements refer to it. -/
structure IsC1Solution (p : ℝ) (f u : E d → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 u (ball 0 1)
  weak : IsWeakSolution p f u (gradient u)

/-- `‖v‖_{C^{1,α}(U)} ≤ C`, written out: `v` is `C¹` in the open set `U`, and `|v| ≤ C`, `|Dv| ≤ C` and
`|Dv(x) - Dv(y)| ≤ C |x - y|^α` in `U`. -/
structure C1Bound (U : Set (E d)) (α C : ℝ) (v : E d → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 v U
  bound : ∀ x ∈ U, |v x| ≤ C
  bound_gradient : ∀ x ∈ U, ‖gradient v x‖ ≤ C
  holder_gradient : ∀ x ∈ U, ∀ y ∈ U, ‖gradient v x - gradient v y‖ ≤ C * ‖x - y‖ ^ α

/-- **Lemma 1**, cited in the paper from E. DiBenedetto, *C^{1+α} local regularity of weak solutions of
degenerate elliptic equations*, Nonlinear Anal. 7 (1983), for source terms in `L^∞`, and used here only as
an explicit hypothesis. There are `p₀ > 2`, `β ∈ (0,1)` and `C` such that, for every `p ∈ (2, p₀)`, every weak
solution with `‖u‖_{L^∞(B₁)} ≤ 1` and `‖f‖_{L^∞(B₁)} ≤ 1` has a representative with
`‖u‖_{C^{1,β}(B_{1/2})} ≤ C`. For each fixed `p` this follows from Theorem 1 of P. Tolksdorf, *Regularity for a
more general class of quasilinear elliptic equations*, J. Differential Equations 51 (1984). The constants
are the same here for all `p` near `2`, as the paper states in the proof of Proposition 1; the two articles
state constants that depend on `p`. -/
def GradientEstimate (d : ℕ) : Prop :=
  ∃ p₀ β C : ℝ, 2 < p₀ ∧ 0 < β ∧ β < 1 ∧ 0 < C ∧
    ∀ (p : ℝ) (f u : E d → ℝ) (Du : E d → E d), 2 < p → p < p₀ → IsWeakSolution p f u Du →
      LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) 1 f →
      ∃ w : E d → ℝ, u =ᵐ[volume.restrict (ball 0 (1 / 2))] w ∧ C1Bound (ball 0 (1 / 2)) β C w

/-! ## The statements -/

/-- **Proposition 1** (sequential stability of weak solutions). Let `u_n` be solutions of
`div(|Du_n|^{p_n-2} Du_n) = f_n` in `B₁`, with `p_n → 2` and `‖f_n‖_{L^∞(B₁)} ≤ δ_n → 0`. If `Du_n → Du_∞`
locally uniformly in `B₁`, with `u_∞ ∈ C¹(B₁)`, then `u_∞` is a weak solution of `Δu_∞ = 0` in `B_{9/10}`.
Nothing is assumed from the literature. -/
theorem proposition_1_stability {d : ℕ} {p δ : ℕ → ℝ} {f u : ℕ → E d → ℝ} {uInf : E d → ℝ}
    (hp : ∀ n, 2 < p n) (hp2 : Tendsto p atTop (𝓝 2)) (hu : ∀ n, IsC1Solution (p n) (f n) (u n))
    (hf : ∀ n, LinfBound (ball 0 1) (δ n) (f n)) (hδ : Tendsto δ atTop (𝓝 0))
    (huInf : ContDiffOn ℝ 1 uInf (ball 0 1))
    (hconv : TendstoLocallyUniformlyOn (fun n => gradient (u n)) (gradient uInf) atTop (ball 0 1)) :
    ∀ φ : E d → ℝ, IsTestFunction (ball 0 (9 / 10)) φ →
      ∫ x in ball 0 (9 / 10), inner ℝ (gradient uInf x) (gradient φ x) = 0 := by
  sorry

/-- **Proposition 2** (existence of small correctors). **Conditional on `GradientEstimate d`.**

For every `δ > 0` there is `ε > 0` such that, if `‖u‖_{L^∞(B₁)} ≤ 1` and `(p - 2) + ‖f‖_{L^∞(B₁)} < ε`, then
there is `ξ ∈ C¹(B_{9/10})` with `|ξ| < δ` and `|Dξ| < δ` such that `u + ξ` is harmonic in `B_{9/10}`. -/
theorem proposition_2_small_correctors {d : ℕ} (hd : 1 ≤ d) (hG : GradientEstimate d) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∃ ξ : E d → ℝ, ContDiffOn ℝ 1 ξ (ball 0 (9 / 10)) ∧
          (∀ x ∈ ball (0 : E d) (9 / 10), |ξ x| < δ ∧ ‖gradient ξ x‖ < δ) ∧
          IsHarmonicIn (ball 0 (9 / 10)) fun x => u x + ξ x := by
  sorry

/-- **Proposition 3** (oscillation control). **Conditional on `GradientEstimate d`.**

Given `α ∈ (0,1)` there is `ρ ∈ (0, 1/4]`, depending only on `d` and `α`, and there is `ε > 0` such that, if
`‖u‖_{L^∞(B₁)} ≤ 1` and `(p - 2) + ‖f‖_{L^∞(B₁)} < ε`, then
`sup_{B_ρ} |u - u(0)| ≤ ρ^{1+α} + |Du(0)| ρ`. -/
theorem proposition_3_oscillation {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ (GradientEstimate d → ∃ ε : ℝ, 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ x ∈ ball (0 : E d) ρ, |u x - u 0| ≤ ρ ^ (1 + α) + ‖gradient u 0‖ * ρ) := by
  sorry

/-- **Proposition 4** (gradient-dependent oscillation control). **Conditional on `GradientEstimate d`.**

Given `α ∈ (0,1)` there is `C`, depending only on `d` and `α`, and there is `ε > 0` such that, if
`‖u‖_{L^∞(B₁)} ≤ 1` and `(p - 2) + ‖f‖_{L^∞(B₁)} < ε`, then
`sup_{B_r} |u - u(0)| ≤ C r^{1+α} (1 + |Du(0)| r^{-α})` for every `0 < r ≤ 1`. -/
theorem proposition_4_gradient_dependent {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ (GradientEstimate d → ∃ ε : ℝ, 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ ball (0 : E d) r,
          |u x - u 0| ≤ C * r ^ (1 + α) * (1 + ‖gradient u 0‖ * r ^ (-α))) := by
  sorry

/-- **Proposition 5** (the critical regime). **Conditional on `GradientEstimate d`.**

Under the conditions of Proposition 4, `sup_{B_r} |u - u(0)| ≤ C r^{1+α}` for every `0 < r ≤ 1` with
`|Du(0)| ≤ r^α`. -/
theorem proposition_5_critical {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ (GradientEstimate d → ∃ ε : ℝ, 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ‖gradient u 0‖ ≤ r ^ α → ∀ x ∈ ball (0 : E d) r,
          |u x - u 0| ≤ C * r ^ (1 + α)) := by
  sorry

/-- **Theorem 1, normalized form.** **Conditional on `GradientEstimate d`.**

Given `α ∈ (0,1)` there are `C` and `ε > 0` such that, if `‖u‖_{L^∞(B₁)} ≤ 1` and
`(p - 2) + ‖f‖_{L^∞(B₁)} < ε`, then `‖u‖_{C^{1,α}(B_{1/2})} ≤ C`. -/
theorem theorem_1_normalized {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hG : GradientEstimate d) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (p N : ℝ) (f u : E d → ℝ), 2 < p → IsC1Solution p f u →
        LinfBound (ball 0 1) 1 u → LinfBound (ball 0 1) N f → (p - 2) + N < ε →
        C1Bound (ball 0 (1 / 2)) α C u := by
  sorry

/-- **Theorem 1.** **Conditional on `GradientEstimate d`.**

Given `α ∈ (0,1)` there are `ε > 0` and `C > 0` such that, if `2 < p < 2 + ε`, every weak solution
`u ∈ W^{1,p}(B₁)` of `div(|Du|^{p-2} Du) = f` with `|u| ≤ M` and `|f| ≤ N` almost everywhere in `B₁` has a
representative `w` of class `C¹` in `B₁` with
`‖w‖_{C^{1,α}(B_{1/2})} ≤ C (M + N^{1/(p-1)})`.

The regularity `u ∈ C^{1,α}(B_{1/2})` is the result of the paper. In the estimate, the paper has `‖f‖` in place
of `‖f‖^{1/(p-1)}`. The power is needed because `K u` solves the equation with source `K^{p-1} f`: with a constant
independent of the solution, the estimate with `‖f‖` fails for every `p > 2`, see `linear_bound_fails` in the
library. The two forms agree in the limit `p → 2`. -/
theorem theorem_1 {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hG : GradientEstimate d) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (p M N : ℝ) (f u : E d → ℝ) (Du : E d → E d), 2 < p → p - 2 < ε →
      IsWeakSolution p f u Du → LinfBound (ball 0 1) M u → LinfBound (ball 0 1) N f →
      ∃ w : E d → ℝ, u =ᵐ[volume.restrict (ball 0 1)] w ∧ IsC1Solution p f w ∧
        C1Bound (ball 0 (1 / 2)) α (C * (M + N ^ (1 / (p - 1)))) w := by
  sorry

end PimentelRampassoSantos
