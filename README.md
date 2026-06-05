# stochasticpde-itocalculus

A complete, sorry-free formalization of Itô's formula with textbook
stochastic-process and stochastic-integral definitions in Lean 4 and Mathlib.

## Main Theorem

The public entry point is
[`ito_formula`](StochasticPDE/ItoCalculus/ItoFormula.lean). It applies to the
canonical textbook structure `ItoProcess`, whose decomposition is

```text
X_t = X_0 + ∫₀ᵗ b_s ds + ∫₀ᵗ σ_s dW_s.
```

For a sufficiently regular `f : ℝ → ℝ → ℝ`, the theorem constructs the
stochastic integral

```text
∫₀ᵗ ∂ₓf(s, X_s) σ_s dW_s
```

as a `TextbookStochasticIntegral`: an `L²` limit of bounded elementary
predictable integrals against the original Brownian motion. Its process is
also proved to be a `NonnegativeMartingale` and equal to the remainder

```text
M_t = f(t, X_t) - f(0, X_0)
      - ∫₀ᵗ (∂ₜf + ∂ₓf b + 1/2 ∂ₓₓf σ²) ds
```

and proves

```text
f(t, X_t) = f(0, X_0)
            + ∫₀ᵗ (∂ₜf + ∂ₓf b + 1/2 ∂ₓₓf σ²) ds
            + ∫₀ᵗ ∂ₓf(s,X_s)σ_s dW_s.
```

Adaptedness, integrability, and the conditional martingale identity are fields
of the returned martingale. The assumptions for the current bounded-coefficient
theorem are bundled in `ItoFormulaHypotheses`.

The construction proves the stochastic associativity identity

```text
∫ H_s d(∫ σ_s dW_s) = ∫ H_s σ_s dW_s.
```

For Itô's formula, `H_s = ∂ₓf(s,X_s)`.

## Textbook Definitions

[`ItoProcess.lean`](StochasticPDE/ItoCalculus/ItoProcess.lean) contains the
public stochastic-calculus objects:

- `Filtration` is an alias for Mathlib's `MeasureTheory.Filtration`.
- `BrownianMotionOn F μ` is Brownian motion relative to the working filtration.
- `DriftProcess F μ` is progressively measurable and pathwise locally integrable.
- `ItoIntegrand F μ` is progressively measurable and locally square-integrable
  on time-probability product space.
- `ElementaryPredictableProcess F` is a bounded predictable step process.
- `StochasticIntegral F μ W σ` is an integral process constructed by
  elementary predictable approximations with L², isometry, and a.e.
  convergence certificates.
- `TextbookStochasticIntegral F μ W σ` is the pointwise textbook `L²`
  completion of bounded elementary predictable integrals.
- `ElementaryL2Approximation` is its named construction certificate, recording
  process convergence, integrand convergence, and integrability of both errors.
- `SimpleProcess.IsBrownianElementary` bundles adaptedness, boundedness, and
  nonnegative partition times for elementary Brownian integrands.
- `ItoProcess F μ` bundles the state process, coefficients, driving Brownian
  motion, stochastic integral, decomposition, progressive measurability, and
  joint measurability.

The coefficient processes are progressively measurable. Path continuity and
the usual conditions belong to `ItoFormulaHypotheses`, because they are
regularity assumptions for the present proof rather than defining data of
every Itô process.

[`ItoFormula.lean`](StochasticPDE/ItoCalculus/ItoFormula.lean) adds:

- `itoFormulaDrift`, the integrand
  `∂ₜf + ∂ₓf b + 1/2 ∂ₓₓf σ²`.
- `itoFormulaMultiplier`, the process `∂ₓf(t,X_t)`.
- `itoFormulaIntegrand`, the Wiener integrand `∂ₓf(t,X_t)σ_t`.
- `itoFormulaStochasticIntegral`, the explicit stochastic integral term.
- `itoRemainder`, the stochastic remainder.
- `ItoFormulaResult`, the resulting stochastic integral and its process identity.
- `itoFormula`, the packaged construction.
- `ito_formula`, the public theorem.

## Proof Implementation

The long analytic proof predates the textbook API and uses the internal
`ItoProcessModel` representation in
[`StochasticIntegration.lean`](StochasticPDE/ItoCalculus/StochasticIntegration.lean).
`ItoProcess.toModel` is the single conversion boundary used by the public
theorem. The older `ItoProcessCore` modules remain available as compatibility
infrastructure but are no longer the primary API.

The proof proceeds through:

1. Elementary stochastic integrals and their martingale property.
2. L² construction and Itô isometry.
3. Gaussian fourth moments and quartic increment bounds.
4. Kolmogorov-Chentsov continuity.
5. Conditional isometry and quadratic-variation convergence.
6. A partition-based Taylor decomposition.
7. L² convergence of all error terms.
8. Preservation of the martingale property under L² limits.
9. Finite-step stochastic associativity and a diagonal `L²` construction of
   the ordinary Wiener integral of `∂ₓf·σ`. Generic diagonal and
   bounded-multiplier closure lemmas keep this machinery out of the public
   Itô-formula proof.

The public proof is deliberately short: the analytic work stays in the
implementation theorem, while the textbook theorem packages the transformed
integrand, its stochastic integral, and the displayed identity.

## Current Scope

- Real-valued processes on nonnegative time.
- A probability measure and a real Brownian driver.
- Globally bounded drift and diffusion coefficients.
- Globally bounded first time derivative and first two spatial derivatives.
- Continuous derivative fields and square-integrable initial state.
- No `sorry`, `admit`, or custom axioms.

## Build

```bash
lake build
```

Lean and Mathlib versions are pinned by `lean-toolchain` and
`lake-manifest.json`.
