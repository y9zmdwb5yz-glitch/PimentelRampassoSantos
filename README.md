# Improved regularity for the p-Poisson equation

A Lean 4 formalization, by Edgard A. Pimentel, of

> E. A. Pimentel, G. C. Rampasso and M. S. Santos, *Improved regularity for the p-Poisson equation*,
> Nonlinearity 33 (2020), 3050–3061, [doi:10.1088/1361-6544/ab7d21](https://doi.org/10.1088/1361-6544/ab7d21).

The equation is `div(|Du|^{p-2} Du) = f` in the unit ball `B₁`, with `p > 2` and `f ∈ L^∞(B₁)`. The main
result says that, for every `α < 1`, solutions are of class `C^{1,α}` in `B_{1/2}` when `p` is close enough
to `2`.

The Lean source was written by an AI agent (Claude); see `automation` in
[`formalization.yaml`](formalization.yaml).

## The results

The statements and all the definitions they use are in [`Challenge.lean`](Challenge.lean).

| Paper | Lean (namespace `PimentelRampassoSantos`) | Assumes Lemma 1? |
| --- | --- | --- |
| Lemma 1: interior `C^{1,β}` estimate (DiBenedetto) | `GradientEstimate`, a hypothesis | not proved |
| Proposition 1: sequential stability | `proposition_1_stability` | No |
| Proposition 2: existence of small correctors | `proposition_2_small_correctors` | Yes |
| Proposition 3: oscillation control | `proposition_3_oscillation` | Yes |
| Proposition 4: gradient-dependent oscillation control | `proposition_4_gradient_dependent` | Yes |
| Proposition 5: the critical regime | `proposition_5_critical` | Yes |
| Theorem 1, for `‖u‖_∞ ≤ 1` and small `f` | `theorem_1_normalized` | Yes |
| Theorem 1 | `theorem_1` | Yes |

## What is assumed

Only one thing: the interior `C^{1,β}` estimate that the paper states as Lemma 1. It is the hypothesis
`GradientEstimate d`. It asks for an exponent `β` and a constant `C` that are the same for all `p` in some
interval `(2, p₀)` and all solutions with `‖u‖_∞ ≤ 1` and `‖f‖_∞ ≤ 1`. The paper needs this uniformity, because
its compactness argument lets `p → 2`, and says so in the proof of Proposition 1.

The hypothesis was compared with the two articles that the paper cites there:

| | Tolksdorf, J. Differential Equations 51 (1984), Theorem 1 | DiBenedetto, Nonlinear Anal. 7 (1983), Theorems 1 and 2 |
| --- | --- | --- |
| Bounded source `f` | Covered by the growth condition (1.7) | By the remark after Theorem 2 and the corollary, for `f ∈ L^q`, `q > p'd`; the proofs are written for the homogeneous case |
| Constants depend on | `d`, `p`, the structure constants, the radius and `‖u‖_∞` | `d`, `p`, the structure constants, the distance to the boundary and `‖u‖_∞` |
| Uniform as `p → 2` | Not stated | Not stated |

So, for each fixed `p`, the hypothesis follows from Tolksdorf's theorem, with a covering of `B_{1/2}` by small
balls. The uniformity for `p` near `2` is not stated in either article. The structure constants of the
`p`-Laplacian are uniform for `p` in `[2,3]`, and reading the two proofs shows no constant that visibly
degenerates as `p → 2`: the exponent enters through factors such as `1/p` and `1/(p-1)`. This is a reading of
the proofs, not a verification, and they rely in turn on results from the book of Ladyzhenskaya and
Ural'tseva, which was not consulted. The uniformity therefore remains part of what is assumed.

No axioms are added: the proofs use only `propext`, `Quot.sound` and `Classical.choice`.

## The proofs

They follow the paper, except where step 5 says otherwise.

1. **Proposition 1.** Pass to the limit in the weak formulation, by dominated convergence.
2. **Proposition 2.** By contradiction. Lemma 1 and the Arzelà–Ascoli theorem give a subsequence that
   converges in `C¹`. By Proposition 1 the limit is harmonic, and `ξ` is the limit minus the solution.
3. **Proposition 3.** Taylor expansion of the harmonic function `u + ξ`, with `ρ` small depending on `d` and
   `α`, and then `ξ` small depending on `ρ`.
4. **Propositions 4 and 5.** Induction on the scales `ρⁿ`, applying Proposition 3 to
   `(u(ρᵏx) - u(0))/A_k`, and then from discrete to continuous radii.
5. **The non-critical regime.** As in the paper, `v(x) = (u(λx) - u(0))/λ^{1+α}` with `λ = |Du(0)|^{1/α}`, so
   that `|Dv(0)| = 1`. The paper then refers to standard results. Here the estimate is proved: near the
   origin the equation is a small perturbation of Laplace's equation, and comparison with harmonic
   functions at every scale gives the decay of `Dv - Dv(0)` in `L²`.
6. **Theorem 1.** The two regimes give the decay of `Du - Du(x₀)` in `L²` at every point `x₀` of `B_{1/2}`,
   which gives the Hölder continuity of `Du`. A scaling removes the normalization.

## Relation to the paper

**The regularity result of the paper is correct, and this formalization confirms it**, given Lemma 1. For
every `α ∈ (0,1)`, if `p > 2` is close enough to `2`, then `u ∈ C^{1,α}(B_{1/2})`. The range of `α` and the
strategy are those of the paper, and Propositions 1 to 5 hold as the paper states them, for
`‖u‖_∞ ≤ 1`. Theorem 1 is formalized for bounded solutions. The Lean version differs from the printed text in two details, which do not affect that result.

1. **The scaling of `f` in the estimate of Theorem 1.** The paper writes `C (‖u‖_∞ + ‖f‖_∞)`; the formal
   statement has `C (‖u‖_∞ + ‖f‖_∞^{1/(p-1)})`. If `u` solves the equation with source `f`, then `Ku` solves it with
   source `K^{p-1} f`, so `1/(p-1)` is the power that agrees with the scaling. When `‖u‖_∞ ≤ 1` and
   `‖f‖_∞` is small, the argument of the paper gives `‖u‖_{C^{1,α}(B_{1/2})} ≤ C`, and this is confirmed as
   `theorem_1_normalized`. The two forms differ when this bound is rescaled to an estimate in terms of the
   norms of `u` and `f`. The linear form then fails for solutions with small norms: it does not hold with a
   constant independent of the solution, for any `p > 2`. This is `linear_bound_fails`, in
   [`Homogeneity.lean`](PimentelRampassoSantos/Homogeneity.lean), with `u = A sin(x₁/δ)`, `A^{p-2} = δ^p`,
   `δ → 0`. The same example applies to the estimate printed in Lemma 1. The hypothesis is stated for
   `‖u‖_∞ ≤ 1` and `‖f‖_∞ ≤ 1`, which is all that the proofs use.
2. **A constant in the induction of Proposition 4.** Going from (9) to (6), the paper omits the term
   `|Du(0)| ρ^{k+1+α}`. The induction closes with `2|Du(0)|ρⁿ` in place of `|Du(0)|ρⁿ`, for `ρ^α ≤ 1/2`. The
   constant `C` of Proposition 4 absorbs the factor, and its statement is the one in the paper.

The authors of the paper agree with both points.

The remaining choices are matters of formulation:

- In Propositions 2 to 5 a bounded solution is one with `‖u‖_∞ ≤ 1`, since `ε` depends on the bound. These
  statements are about solutions of class `C¹`, because they evaluate `u` and `Du` at points.
- Theorem 1 is stated for bounded solutions, `u ∈ W^{1,p}(B₁) ∩ L^∞(B₁)`. The paper writes `u ∈ W^{1,p}(B₁)`, with
  `‖u‖_∞` in the estimate. The local boundedness of weak solutions is a classical result, and is not
  formalized here.
- Proposition 1 assumes only the locally uniform convergence of the gradients, with no rate for `p_n` and
  `f_n`. It takes `p_n > 2`, as in assumption A1 of the paper.
- In Proposition 3, `ρ ≪ 1` is `ρ ≤ 1/4`. In Propositions 4 and 5 the radii are `0 < r ≤ 1`.
- The results that Section 4.2 of the paper calls standard are proved here, as described in step 5 above.
- Remark 1 of the paper, on `f ∈ L^q`, is not formalized.

## Layout

- `Challenge.lean`: definitions and statements, for the reader to audit.
- `Solution.lean`: the same statements, proved from the library.
- `PimentelRampassoSantos/`: the proofs. `Stability` is Proposition 1; `Correctors` is Propositions 2 and 3;
  `Critical` is Propositions 4 and 5; `Weyl`, `Flux`, `Decay` and `Noncritical` are the non-critical regime;
  `Main` is Theorem 1; `Homogeneity` is the example on the dependence on `f`. `Poisson`, `Kernel`, `Average`,
  `Harmonic`, `Tools` and `Compactness` are adapted from the formalization of a paper of E. A. Pimentel and
  J. M. Urbano.
- `comparator.json`, `formalization.yaml`: configuration and metadata for the
  [Palomar registry](https://submit.palomar-registry.org/).

## Checking it

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # Linux only, needs bubblewrap
```

## Authorship and licence

E. A. Pimentel, one of the three authors of the paper, is the author and the responsible maintainer of this
formalization. G. C. Rampasso and M. S. Santos endorse it, and agree with the two differences described above and with the
registration of this work. The Lean code and documentation were written by an AI agent (Claude Opus 5.6 in Claude
Code) at the request of E. A. Pimentel. The licence is Apache-2.0.
