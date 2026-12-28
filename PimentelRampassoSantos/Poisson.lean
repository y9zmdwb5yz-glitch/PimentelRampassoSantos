module

public import PimentelRampassoSantos.Defs

@[expose] public section

/-!
# Auxiliary definitions, not used in the statements

This file and the files `Kernel`, `Average`, `Harmonic` and `Compactness` are adapted from the
formalization of E. A. Pimentel and J. M. Urbano, *Existence and improved regularity for a nonlinear system
with collapsing ellipticity* (project `PimentelUrbano`, Apache-2.0).
-/

open Set Filter Topology MeasureTheory Metric

namespace PimentelRampassoSantos

variable {d : ℕ}

/-- `-Δθ = F` in `U` in the sense of distributions. -/
def IsWeakPoisson (U : Set (E d)) (F θ : E d → ℝ) : Prop :=
  ∀ φ : E d → ℝ, IsTestFunction U φ →
    ∫ x in U, θ x * lap φ x = - ∫ x in U, F x * φ x

/-- A bound in `C^{1,β}(Ū)`. -/
structure C1HolderBound (U : Set (E d)) (β C : ℝ) (v : E d → ℝ) : Prop where
  continuousOn : ContinuousOn v (closure U)
  contDiffOn : ContDiffOn ℝ 1 v U
  bound : ∀ x ∈ closure U, |v x| ≤ C
  lipschitz : ∀ x ∈ closure U, ∀ y ∈ closure U, |v x - v y| ≤ C * ‖x - y‖
  bound_deriv : ∀ x ∈ U, ‖fderiv ℝ v x‖ ≤ C
  holder_deriv : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ C * ‖x - y‖ ^ β

/-- The polynomial `P(x) = a + b · x + ½ xᵀ M x`. -/
noncomputable def quadPoly (a : ℝ) (b : E d) (M : Matrix (Fin d) (Fin d) ℝ) (x : E d) : ℝ :=
  a + inner ℝ b x + (1 / 2) * ∑ i, ∑ j, M i j * x i * x j

end PimentelRampassoSantos
