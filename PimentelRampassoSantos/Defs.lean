module

public import Mathlib

@[expose] public section

/-!
# Definitions used in the main statements

These definitions are repeated verbatim in `Challenge.lean`, which does not import project files.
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

end PimentelRampassoSantos
