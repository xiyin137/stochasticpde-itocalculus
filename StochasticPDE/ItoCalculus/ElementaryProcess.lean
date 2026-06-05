/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.SimpleProcess

/-!
# Elementary Predictable Processes

This file provides the textbook-facing finite-step integrand used to construct
the Itô integral. An `ElementaryPredictableProcess` has `n` intervals and
`n + 1` partition points

`0 = t₀ < t₁ < ... < tₙ`.

Its value on `[tᵢ, tᵢ₊₁)` is bounded and measurable with respect to
`F_{tᵢ}`. The older `SimpleProcess` type is retained as an implementation
format while the proof chain is migrated.
-/

namespace SPDE

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bounded elementary predictable process on a finite partition. -/
structure ElementaryPredictableProcess (F : Filtration Ω ℝ) where
  /-- Number of time intervals. -/
  n : ℕ
  /-- The `n + 1` partition points. -/
  times : Fin (n + 1) → ℝ
  /-- The value on the interval `[tᵢ, tᵢ₊₁)`. -/
  values : Fin n → Ω → ℝ
  /-- The partition begins at time zero. -/
  initial : times 0 = 0
  /-- Partition points are strictly increasing. -/
  strictlyMono : StrictMono times
  /-- Each interval value is known at the left endpoint. -/
  adapted : ∀ i : Fin n,
    @Measurable Ω ℝ (F.σ_algebra (times i.castSucc)) _ (values i)
  /-- Each interval value is bounded. -/
  bounded : ∀ i : Fin n, ∃ C : ℝ, ∀ ω, |values i ω| ≤ C

namespace ElementaryPredictableProcess

variable {F : Filtration Ω ℝ}

/-- Every partition point of an elementary predictable process is nonnegative. -/
theorem time_nonneg (H : ElementaryPredictableProcess F) (i : Fin (H.n + 1)) :
    0 ≤ H.times i := by
  rw [← H.initial]
  exact H.strictlyMono.monotone (Fin.zero_le i)

/-- Convert the textbook representation to the legacy representation used by
the existing stochastic-integral implementation. The extra final value is zero
and is never used by the legacy summation. -/
def toSimpleProcess (H : ElementaryPredictableProcess F) : SimpleProcess F where
  n := H.n + 1
  times := H.times
  values i :=
    if hi : (i : ℕ) < H.n then H.values ⟨i, hi⟩ else fun _ => 0
  increasing := fun i j hij => H.strictlyMono hij
  adapted := by
    intro i
    by_cases hi : (i : ℕ) < H.n
    · simp only [hi, dite_true]
      exact (H.adapted ⟨i, hi⟩).mono (F.le_ambient _) le_rfl
    · simp only [hi, dite_false]
      exact measurable_const

@[simp] theorem toSimpleProcess_n (H : ElementaryPredictableProcess F) :
    H.toSimpleProcess.n = H.n + 1 := rfl

@[simp] theorem toSimpleProcess_times (H : ElementaryPredictableProcess F)
    (i : Fin (H.n + 1)) :
    H.toSimpleProcess.times i = H.times i := rfl

@[simp] theorem toSimpleProcess_values (H : ElementaryPredictableProcess F)
    (i : Fin H.n) :
    H.toSimpleProcess.values i.castSucc = H.values i := by
  simp [toSimpleProcess, i.isLt]

/-- The legacy representation retains filtration-adaptedness at every
nonterminal partition point. -/
theorem toSimpleProcess_adapted (H : ElementaryPredictableProcess F)
    (i : Fin H.toSimpleProcess.n) :
    @Measurable Ω ℝ (F.σ_algebra (H.toSimpleProcess.times i)) _
      (H.toSimpleProcess.values i) := by
  by_cases hi : (i : ℕ) < H.n
  · simpa [toSimpleProcess, hi] using H.adapted ⟨i, hi⟩
  · simp [toSimpleProcess, hi]

/-- The legacy representation retains boundedness. -/
theorem toSimpleProcess_bounded (H : ElementaryPredictableProcess F)
    (i : Fin H.toSimpleProcess.n) :
    ∃ C : ℝ, ∀ ω, |H.toSimpleProcess.values i ω| ≤ C := by
  by_cases hi : (i : ℕ) < H.n
  · simpa [toSimpleProcess, hi] using H.bounded ⟨i, hi⟩
  · exact ⟨0, by simp [toSimpleProcess, hi]⟩

/-- The legacy representation retains nonnegative partition times. -/
theorem toSimpleProcess_times_nonneg (H : ElementaryPredictableProcess F)
    (i : Fin H.toSimpleProcess.n) :
    0 ≤ H.toSimpleProcess.times i :=
  H.time_nonneg i

/-- The time-indexed step function represented by an elementary predictable
process. -/
noncomputable def valueAtTime (H : ElementaryPredictableProcess F) (t : ℝ) (ω : Ω) : ℝ :=
  H.toSimpleProcess.valueAtTime t ω

/-- The stochastic integral of an elementary predictable process, delegated
to the existing finite-sum implementation. -/
noncomputable def stochasticIntegral_at (H : ElementaryPredictableProcess F)
    (W : BrownianMotion Ω μ) (t : ℝ) : Ω → ℝ :=
  H.toSimpleProcess.stochasticIntegral_at W t

/-- Elementary predictable stochastic integrals satisfy the martingale
set-integral property when the integrand filtration is contained in the
Brownian filtration. -/
theorem stochasticIntegral_at_martingale
    (H : ElementaryPredictableProcess F)
    (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (hF : ∀ t, F.σ_algebra t ≤ W.F.σ_algebra t)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (A : Set Ω) (hA : @MeasurableSet Ω (W.F.σ_algebra s) A) :
    ∫ ω in A, H.stochasticIntegral_at W t ω ∂μ =
    ∫ ω in A, H.stochasticIntegral_at W s ω ∂μ := by
  apply SimpleProcess.stochasticIntegral_at_martingale
  · intro i
    exact (H.toSimpleProcess_adapted i).mono (hF _) le_rfl
  · exact H.toSimpleProcess_bounded
  · exact H.toSimpleProcess_times_nonneg
  · exact hs
  · exact hst
  · exact hA

end ElementaryPredictableProcess

end SPDE
