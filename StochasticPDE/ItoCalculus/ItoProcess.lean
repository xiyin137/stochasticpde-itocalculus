/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.ElementaryProcess
import StochasticPDE.ItoCalculus.StochasticIntegration
import Mathlib.Algebra.Order.Chebyshev

/-!
# Textbook Itô Processes

This module separates the mathematical definition of an Itô process from the
construction data used by the long analytic proof.

An `ItoProcess` consists of

* a Brownian motion relative to the working filtration,
* progressively measurable drift and diffusion coefficients,
* a stochastic integral constructed from elementary predictable processes,
* the decomposition `X_t = X_0 + ∫₀ᵗ b_s ds + ∫₀ᵗ σ_s dW_s`,
* progressive measurability of the state process.

`ItoProcessModel` is the older proof-oriented structure. The conversion
`ItoProcess.toModel` is the only boundary between the textbook API and that
implementation.
-/

namespace SPDE

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Brownian motion relative to a specified working filtration. -/
structure BrownianMotionOn (F : Filtration Ω ℝ) (μ : Measure Ω) where
  toBrownianMotion : BrownianMotion Ω μ
  filtration_eq : toBrownianMotion.F = F

namespace BrownianMotionOn

variable {F : Filtration Ω ℝ}

/-- The Brownian sample process. -/
abbrev process (W : BrownianMotionOn F μ) : ℝ → Ω → ℝ :=
  W.toBrownianMotion.process

/-- Brownian motion is adapted to the specified filtration. -/
theorem adapted (W : BrownianMotionOn F μ) (t : ℝ) :
    @Measurable Ω ℝ (F.σ_algebra t) _ (W.process t) := by
  simpa only [W.filtration_eq] using W.toBrownianMotion.toAdapted.adapted t

end BrownianMotionOn

/-- A progressively measurable drift coefficient, locally integrable along
every sample path. -/
structure DriftProcess (F : Filtration Ω ℝ) (μ : Measure Ω) where
  process : ℝ → Ω → ℝ
  progressive : MeasureTheory.ProgMeasurable F process
  jointly_measurable : Measurable (Function.uncurry process)
  locally_integrable : ∀ ω t, 0 ≤ t →
    IntegrableOn (fun s => process s ω) (Set.Icc 0 t) volume

namespace DriftProcess

variable {F : Filtration Ω ℝ}

/-- Progressive measurability implies adaptedness. -/
theorem adapted (b : DriftProcess F μ) (t : ℝ) :
    @Measurable Ω ℝ (F.σ_algebra t) _ (b.process t) :=
  (b.progressive.stronglyAdapted t).measurable

end DriftProcess

/-- A progressively measurable Itô integrand that is locally square-integrable
on product space. -/
structure ItoIntegrand (F : Filtration Ω ℝ) (μ : Measure Ω) where
  process : ℝ → Ω → ℝ
  progressive : MeasureTheory.ProgMeasurable F process
  jointly_measurable : Measurable (Function.uncurry process)
  locally_square_integrable : ∀ t, 0 ≤ t →
    Integrable (fun p : ℝ × Ω => (process p.1 p.2) ^ 2)
      ((volume.restrict (Set.Icc 0 t)).prod μ)

namespace ItoIntegrand

variable {F : Filtration Ω ℝ}

/-- Progressive measurability implies adaptedness. -/
theorem adapted (σ : ItoIntegrand F μ) (t : ℝ) :
    @Measurable Ω ℝ (F.σ_algebra t) _ (σ.process t) :=
  (σ.progressive.stronglyAdapted t).measurable

/-- The integrated square is integrable as a random variable. -/
theorem squareIntegral_integrable [SFinite μ] (σ : ItoIntegrand F μ)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => ∫ s in Set.Icc 0 t, (σ.process s ω)^2 ∂volume) μ :=
  (σ.locally_square_integrable t ht).integral_prod_right

end ItoIntegrand

/-- A bounded elementary predictable process on nonnegative time for a given
Brownian filtration. -/
structure SimpleProcess.IsBrownianElementary {F : Filtration Ω ℝ}
    (H : SimpleProcess F) (W : BrownianMotion Ω μ) : Prop where
  adapted : ∀ i : Fin H.n,
    @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i)
  bounded : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C
  times_nonneg : ∀ i : Fin H.n, 0 ≤ H.times i

/-- The stochastic integral of an Itô integrand against Brownian motion.

The approximating sequence is expressed with textbook elementary predictable
processes. The convergence fields are the construction certificate used by
the existing analytic development. -/
structure StochasticIntegral (F : Filtration Ω ℝ) (μ : Measure Ω)
    (W : BrownianMotionOn F μ) (σ : ItoIntegrand F μ) where
  process : ℝ → Ω → ℝ
  process_sq_integrable : ∀ t, 0 ≤ t →
    Integrable (fun ω => (process t ω) ^ 2) μ
  approximants : ℕ → ElementaryPredictableProcess F
  integral_L2_tendsto : ∀ t, 0 ≤ t →
    Filter.Tendsto
      (fun n => ∫ ω,
        ((approximants n).stochasticIntegral_at W.toBrownianMotion t ω -
          process t ω)^2 ∂μ)
      Filter.atTop (nhds 0)
  isometry_tendsto : ∀ t, 0 ≤ t →
    Filter.Tendsto
      (fun n => ∫ ω,
        ((approximants n).stochasticIntegral_at W.toBrownianMotion t ω)^2 ∂μ)
      Filter.atTop
      (nhds (∫ ω, (∫ s in Set.Icc 0 t, (σ.process s ω)^2 ∂volume) ∂μ))
  integrand_L2_tendsto : ∀ t, 0 ≤ t →
    Filter.Tendsto
      (fun n => ∫ ω, (∫ s in Set.Icc 0 t,
        ((approximants n).valueAtTime s ω - σ.process s ω)^2 ∂volume) ∂μ)
      Filter.atTop (nhds 0)
  ae_tendsto : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ,
    Filter.Tendsto
      (fun n => (approximants n).stochasticIntegral_at W.toBrownianMotion t ω)
      Filter.atTop (nhds (process t ω))

namespace StochasticIntegral

variable {F : Filtration Ω ℝ} {W : BrownianMotionOn F μ}
  {σ : ItoIntegrand F μ}

/-- The stochastic-integral process is strongly measurable modulo null sets. -/
theorem process_aestronglyMeasurable [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ) (t : ℝ) (ht : 0 ≤ t) :
    AEStronglyMeasurable (I.process t) μ := by
  apply aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun n => (I.approximants n).stochasticIntegral_at W.toBrownianMotion t)
  · intro n
    exact (SimpleProcess.stochasticIntegral_at_integrable
      (I.approximants n).toSimpleProcess W.toBrownianMotion
      (fun i => by
        simpa only [W.filtration_eq] using
          (I.approximants n).toSimpleProcess_adapted i)
      (I.approximants n).toSimpleProcess_bounded
      (I.approximants n).toSimpleProcess_times_nonneg t ht).aestronglyMeasurable
  · exact I.ae_tendsto t ht

/-- Square integrability implies integrability on the probability space. -/
theorem process_integrable [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (I.process t) μ := by
  have hsq := I.process_sq_integrable t ht
  refine (hsq.add (integrable_const 1)).mono'
    (I.process_aestronglyMeasurable t ht) ?_
  filter_upwards with ω
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|I.process t ω| - 1), sq_abs (I.process t ω),
    abs_nonneg (I.process t ω)]

/-- The original process and each elementary approximation differ by an
integrable square. -/
theorem approximant_sub_process_sq_integrable [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω =>
      ((I.approximants n).stochasticIntegral_at W.toBrownianMotion t ω -
        I.process t ω) ^ 2) μ := by
  exact SimpleProcess.stochasticIntegral_at_sub_sq_integrable
    (I.approximants n).toSimpleProcess W.toBrownianMotion
    (fun i => by
      simpa only [W.filtration_eq] using
        (I.approximants n).toSimpleProcess_adapted i)
    (I.approximants n).toSimpleProcess_bounded
    (I.approximants n).toSimpleProcess_times_nonneg
    (I.process t) (I.process_integrable t ht)
    (I.process_sq_integrable t ht) t ht

/-- The process of the `n`th elementary stochastic-integral approximation. -/
noncomputable def approximantIntegrator
    (I : StochasticIntegral F μ W σ) (n : ℕ) :
    SimpleProcess.IntegratorProcess Ω :=
  ⟨fun t => (I.approximants n).stochasticIntegral_at W.toBrownianMotion t⟩

/-- The limiting stochastic-integral process, regarded as an integrator. -/
abbrev integrator (I : StochasticIntegral F μ W σ) :
    SimpleProcess.IntegratorProcess Ω :=
  ⟨I.process⟩

/-- A fixed bounded elementary multiplier carries the defining elementary
approximations of an Itô integral to the corresponding composed finite sum in
`L²`. -/
theorem integralAgainst_approximants_L2_tendsto
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (t : ℝ) (ht : 0 ≤ t) :
    Filter.Tendsto
      (fun n => ∫ ω,
        (H.integralAgainst (I.approximantIntegrator n) t ω -
          H.integralAgainst I.integrator t ω) ^ 2 ∂μ)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC_nonneg, hC⟩ := H.valueAtTime_uniform_bounded hH_bdd
  let err : ℕ → ℝ → Ω → ℝ := fun n u ω =>
    (I.approximants n).stochasticIntegral_at W.toBrownianMotion u ω -
      I.process u ω
  let term : ℕ → Fin H.n → Ω → ℝ := fun n i ω =>
    if hi : (i : ℕ) + 1 < H.n then
      H.values i ω *
        (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
         err n (min (H.times i) t) ω)
    else 0
  have hrewrite : ∀ n ω,
      H.integralAgainst (I.approximantIntegrator n) t ω -
          H.integralAgainst I.integrator t ω =
        ∑ i : Fin H.n, term n i ω := by
    intro n ω
    simp only [SimpleProcess.integralAgainst, approximantIntegrator,
      term, err, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (i : ℕ) + 1 < H.n
    · simp only [dif_pos hi]
      ring
    · simp only [dif_neg hi, sub_zero]
  have herr_sq_int : ∀ n u, 0 ≤ u →
      Integrable (fun ω => (err n u ω) ^ 2) μ := by
    intro n u hu
    exact I.approximant_sub_process_sq_integrable n u hu
  have hterm_bound : ∀ n i ω,
      (term n i ω) ^ 2 ≤
        if hi : (i : ℕ) + 1 < H.n then
          2 * C ^ 2 *
            ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
             (err n (min (H.times i) t) ω) ^ 2)
        else 0 := by
    intro n i ω
    by_cases hi : (i : ℕ) + 1 < H.n
    · simp only [term, dif_pos hi]
      have hval : |H.values i ω| ≤ C :=
        (H.valueAtTime_partition_time i hi ▸ hC (H.times i) ω)
      have hval_sq : (H.values i ω) ^ 2 ≤ C ^ 2 := by
        nlinarith [sq_abs (H.values i ω), abs_nonneg (H.values i ω)]
      have hdiff : (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
          err n (min (H.times i) t) ω) ^ 2 ≤
          2 * ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
            (err n (min (H.times i) t) ω) ^ 2) := by
        nlinarith [sq_nonneg
          (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω +
           err n (min (H.times i) t) ω)]
      rw [mul_pow]
      have hfirst := mul_le_mul_of_nonneg_right hval_sq (sq_nonneg
        (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
         err n (min (H.times i) t) ω))
      have hsecond := mul_le_mul_of_nonneg_left hdiff (sq_nonneg C)
      nlinarith
    · simp [term, hi]
  have hupper_tendsto : Filter.Tendsto
      (fun n => (H.n : ℝ) * ∑ i : Fin H.n,
        if hi : (i : ℕ) + 1 < H.n then
          2 * C ^ 2 *
            ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
             (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
        else 0)
      Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto
        (fun n => ∑ i : Fin H.n,
          if hi : (i : ℕ) + 1 < H.n then
            2 * C ^ 2 *
              ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
               (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
          else 0)
        Filter.atTop (nhds 0) := by
      have hsum' := tendsto_finset_sum (s := Finset.univ)
        (f := fun i : Fin H.n => fun n =>
          if hi : (i : ℕ) + 1 < H.n then
            2 * C ^ 2 *
              ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
               (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
          else 0)
        (a := fun _ => (0 : ℝ)) (x := Filter.atTop) (by
          intro i _
          by_cases hi : (i : ℕ) + 1 < H.n
          · simp only [dif_pos hi]
            have hu1 : 0 ≤ min (H.times ⟨(i : ℕ) + 1, hi⟩) t :=
              le_min (hH_nn _) ht
            have hu0 : 0 ≤ min (H.times i) t := le_min (hH_nn i) ht
            have h1 := I.integral_L2_tendsto
              (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) hu1
            have h0 := I.integral_L2_tendsto (min (H.times i) t) hu0
            simpa [err, mul_zero] using
              tendsto_const_nhds.mul (h1.add h0)
          · simp only [dif_neg hi]
            exact tendsto_const_nhds)
      simpa using hsum'
    simpa [mul_zero] using tendsto_const_nhds.mul hsum
  apply squeeze_zero (g := fun n => (H.n : ℝ) * ∑ i : Fin H.n,
    if hi : (i : ℕ) + 1 < H.n then
      2 * C ^ 2 *
        ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
         (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
    else 0)
  · intro n
    exact integral_nonneg fun ω => sq_nonneg _
  · intro n
    rw [show (fun ω =>
        (H.integralAgainst (I.approximantIntegrator n) t ω -
          H.integralAgainst I.integrator t ω) ^ 2) =
        (fun ω => (∑ i : Fin H.n, term n i ω) ^ 2) by
      ext ω
      rw [hrewrite]]
    have hpoint : ∀ ω,
        (∑ i : Fin H.n, term n i ω) ^ 2 ≤
          (H.n : ℝ) * ∑ i : Fin H.n,
            (if hi : (i : ℕ) + 1 < H.n then
              2 * C ^ 2 *
                ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
                 (err n (min (H.times i) t) ω) ^ 2)
            else 0) := by
      intro ω
      calc
        (∑ i : Fin H.n, term n i ω) ^ 2
            ≤ (H.n : ℝ) * ∑ i : Fin H.n, (term n i ω) ^ 2 := by
              simpa using (@sq_sum_le_card_mul_sum_sq
                (Fin H.n) ℝ _ _ _ _ Finset.univ (fun i => term n i ω))
        _ ≤ (H.n : ℝ) * ∑ i : Fin H.n,
            (if hi : (i : ℕ) + 1 < H.n then
              2 * C ^ 2 *
                ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
                 (err n (min (H.times i) t) ω) ^ 2)
            else 0) := by
              apply mul_le_mul_of_nonneg_left
              · exact Finset.sum_le_sum fun i _ => hterm_bound n i ω
              · positivity
    have hupper_int : Integrable (fun ω =>
        (H.n : ℝ) * ∑ i : Fin H.n,
          (if hi : (i : ℕ) + 1 < H.n then
            2 * C ^ 2 *
              ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
               (err n (min (H.times i) t) ω) ^ 2)
          else 0)) μ := by
      apply Integrable.const_mul
      apply integrable_finset_sum
      intro i _
      by_cases hi : (i : ℕ) + 1 < H.n
      · simp only [dif_pos hi]
        exact ((herr_sq_int n _ (le_min (hH_nn _) ht)).add
          (herr_sq_int n _ (le_min (hH_nn i) ht))).const_mul _
      · simp only [dif_neg hi]
        exact integrable_zero _ _ μ
    calc
      ∫ ω, (∑ i : Fin H.n, term n i ω) ^ 2 ∂μ
          ≤ ∫ ω, (H.n : ℝ) * ∑ i : Fin H.n,
              (if hi : (i : ℕ) + 1 < H.n then
                2 * C ^ 2 *
                  ((err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
                   (err n (min (H.times i) t) ω) ^ 2)
              else 0) ∂μ :=
            integral_mono_of_nonneg
              (ae_of_all _ fun ω => sq_nonneg _) hupper_int
              (ae_of_all _ hpoint)
      _ = (H.n : ℝ) * ∑ i : Fin H.n,
          if hi : (i : ℕ) + 1 < H.n then
            2 * C ^ 2 *
              ((∫ ω, (err n (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 ∂μ) +
               (∫ ω, (err n (min (H.times i) t) ω) ^ 2 ∂μ))
          else 0 := by
            rw [integral_const_mul]
            rw [integral_finset_sum]
            · apply congrArg ((H.n : ℝ) * ·)
              apply Finset.sum_congr rfl
              intro i _
              by_cases hi : (i : ℕ) + 1 < H.n
              · simp only [dif_pos hi]
                rw [integral_const_mul,
                  integral_add
                    (herr_sq_int n _ (le_min (hH_nn _) ht))
                    (herr_sq_int n _ (le_min (hH_nn i) ht))]
              · simp [hi]
            · intro i _
              by_cases hi : (i : ℕ) + 1 < H.n
              · simp only [dif_pos hi]
                exact ((herr_sq_int n _ (le_min (hH_nn _) ht)).add
                  (herr_sq_int n _ (le_min (hH_nn i) ht))).const_mul _
              · simp only [dif_neg hi]
                exact integrable_zero _ _ μ
  · exact hupper_tendsto

/-- The squared error in the elementary-multiplier approximation is
integrable. -/
theorem integralAgainst_approximant_sub_sq_integrable
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω =>
      (H.integralAgainst (I.approximantIntegrator n) t ω -
        H.integralAgainst I.integrator t ω) ^ 2) μ := by
  obtain ⟨C, _, hC⟩ := H.valueAtTime_uniform_bounded hH_bdd
  let err : ℝ → Ω → ℝ := fun u ω =>
    (I.approximants n).stochasticIntegral_at W.toBrownianMotion u ω -
      I.process u ω
  let term : Fin H.n → Ω → ℝ := fun i ω =>
    if hi : (i : ℕ) + 1 < H.n then
      H.values i ω *
        (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
         err (min (H.times i) t) ω)
    else 0
  have hrewrite : ∀ ω,
      H.integralAgainst (I.approximantIntegrator n) t ω -
          H.integralAgainst I.integrator t ω =
        ∑ i : Fin H.n, term i ω := by
    intro ω
    simp only [SimpleProcess.integralAgainst, approximantIntegrator,
      term, err, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (i : ℕ) + 1 < H.n
    · simp only [dif_pos hi]
      ring
    · simp only [dif_neg hi, sub_zero]
  have herr_sq_int : ∀ u, 0 ≤ u →
      Integrable (fun ω => (err u ω) ^ 2) μ := by
    intro u hu
    exact I.approximant_sub_process_sq_integrable n u hu
  have hupper_int : Integrable (fun ω =>
      (H.n : ℝ) * ∑ i : Fin H.n,
        if hi : (i : ℕ) + 1 < H.n then
          2 * C ^ 2 *
            ((err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
             (err (min (H.times i) t) ω) ^ 2)
        else 0) μ := by
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro i _
    by_cases hi : (i : ℕ) + 1 < H.n
    · simp only [dif_pos hi]
      exact ((herr_sq_int _ (le_min (hH_nn _) ht)).add
        (herr_sq_int _ (le_min (hH_nn i) ht))).const_mul _
    · simp only [dif_neg hi]
      exact integrable_zero _ _ μ
  have hlower_asm : AEStronglyMeasurable (fun ω =>
      (H.integralAgainst (I.approximantIntegrator n) t ω -
        H.integralAgainst I.integrator t ω) ^ 2) μ := by
    have hsum_asm : AEStronglyMeasurable
        (fun ω => ∑ i : Fin H.n, term i ω) μ := by
      exact (Finset.aestronglyMeasurable_sum (μ := μ) Finset.univ
        (f := fun (i : Fin H.n) (ω : Ω) => term i ω)
        (fun i _ => by
          by_cases hi : (i : ℕ) + 1 < H.n
          · dsimp only [term]
            simp only [hi]
            have hu1 : 0 ≤ min (H.times ⟨(i : ℕ) + 1, hi⟩) t :=
              le_min (hH_nn _) ht
            have hu0 : 0 ≤ min (H.times i) t := le_min (hH_nn i) ht
            have hI1 : AEStronglyMeasurable
                (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t)) μ :=
              (SimpleProcess.stochasticIntegral_at_integrable
                (I.approximants n).toSimpleProcess W.toBrownianMotion
                (fun j => by
                  simpa only [W.filtration_eq] using
                    (I.approximants n).toSimpleProcess_adapted j)
                (I.approximants n).toSimpleProcess_bounded
                (I.approximants n).toSimpleProcess_times_nonneg _ hu1
              ).aestronglyMeasurable.sub
                (I.process_aestronglyMeasurable _ hu1)
            have hI0 : AEStronglyMeasurable (err (min (H.times i) t)) μ :=
              (SimpleProcess.stochasticIntegral_at_integrable
                (I.approximants n).toSimpleProcess W.toBrownianMotion
                (fun j => by
                  simpa only [W.filtration_eq] using
                    (I.approximants n).toSimpleProcess_adapted j)
                (I.approximants n).toSimpleProcess_bounded
                (I.approximants n).toSimpleProcess_times_nonneg _ hu0
              ).aestronglyMeasurable.sub
                (I.process_aestronglyMeasurable _ hu0)
            exact (H.adapted i).aestronglyMeasurable.mul (hI1.sub hI0)
          · dsimp only [term]
            simp only [hi]
            exact aestronglyMeasurable_const)).congr
        (ae_of_all _ fun ω => Finset.sum_apply ω Finset.univ _)
    exact (hsum_asm.pow 2).congr (ae_of_all _ fun ω =>
      congrArg (fun x : ℝ => x ^ 2) (hrewrite ω).symm)
  apply hupper_int.mono' hlower_asm
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hrewrite]
  calc
    (∑ i : Fin H.n, term i ω) ^ 2
        ≤ (H.n : ℝ) * ∑ i : Fin H.n, (term i ω) ^ 2 := by
          simpa using (@sq_sum_le_card_mul_sum_sq
            (Fin H.n) ℝ _ _ _ _ Finset.univ (fun i => term i ω))
    _ ≤ (H.n : ℝ) * ∑ i : Fin H.n,
        (if hi : (i : ℕ) + 1 < H.n then
          2 * C ^ 2 *
            ((err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
             (err (min (H.times i) t) ω) ^ 2)
        else 0) := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro i _
        by_cases hi : (i : ℕ) + 1 < H.n
        · simp only [term, dif_pos hi]
          have hval : |H.values i ω| ≤ C :=
            (H.valueAtTime_partition_time i hi ▸ hC (H.times i) ω)
          have hval_sq : (H.values i ω) ^ 2 ≤ C ^ 2 := by
            nlinarith [sq_abs (H.values i ω), abs_nonneg (H.values i ω)]
          have hdiff : (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
              err (min (H.times i) t) ω) ^ 2 ≤
              2 * ((err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω) ^ 2 +
                (err (min (H.times i) t) ω) ^ 2) := by
            nlinarith [sq_nonneg
              (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω +
               err (min (H.times i) t) ω)]
          rw [mul_pow]
          have hfirst := mul_le_mul_of_nonneg_right hval_sq (sq_nonneg
            (err (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
             err (min (H.times i) t) ω))
          have hsecond := mul_le_mul_of_nonneg_left hdiff (sq_nonneg C)
          nlinarith
        · simp [term, hi]
      · positivity

/-- A bounded simple-process integral against the constructed martingale part
is strongly measurable. -/
theorem integralAgainst_aestronglyMeasurable
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (t : ℝ) (ht : 0 ≤ t) :
    AEStronglyMeasurable (H.integralAgainst I.integrator t) μ := by
  unfold SimpleProcess.integralAgainst
  exact (Finset.aestronglyMeasurable_sum (μ := μ) Finset.univ
    (f := fun (i : Fin H.n) ω =>
      if hi : (i : ℕ) + 1 < H.n then
        H.values i ω *
          (I.process (min (H.times ⟨(i : ℕ) + 1, hi⟩) t) ω -
           I.process (min (H.times i) t) ω)
      else 0)
    (fun i _ => by
      by_cases hi : (i : ℕ) + 1 < H.n
      · simp only [dif_pos hi]
        exact (H.adapted i).aestronglyMeasurable.mul
          ((I.process_aestronglyMeasurable _
              (le_min (hH_nn _) ht)).sub
            (I.process_aestronglyMeasurable _
              (le_min (hH_nn i) ht)))
      · simp only [dif_neg hi]
        exact aestronglyMeasurable_const)).congr
    (ae_of_all _ fun ω => Finset.sum_apply ω Finset.univ _)

/-- A bounded simple-process integral against the constructed martingale part
is square-integrable. -/
theorem integralAgainst_sq_integrable
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH_adapted : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.toBrownianMotion.F.σ_algebra (H.times i)) _
        (H.values i))
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hH_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => (H.integralAgainst I.integrator t ω) ^ 2) μ := by
  let K := (I.approximants 0).toSimpleProcess
  let S := H.mergedProductProcess K
  have hS_sq : Integrable
      (fun ω => (S.stochasticIntegral_at W.toBrownianMotion t ω) ^ 2) μ := by
    simpa using SimpleProcess.stochasticIntegral_at_sub_sq_integrable
      S W.toBrownianMotion
      (H.mergedProductProcess_adapted_BM K W.toBrownianMotion
        hH_adapted (fun i => by
          simpa only [W.filtration_eq] using
            (I.approximants 0).toSimpleProcess_adapted i))
      (H.mergedProductProcess_bounded K hH_bdd
        (I.approximants 0).toSimpleProcess_bounded)
      (H.mergedProductProcess_nonneg_times K hH_nn
        (I.approximants 0).toSimpleProcess_times_nonneg)
      (fun _ => 0) (integrable_zero _ _ μ)
      (by simp) t ht
  have hdiff := I.integralAgainst_approximant_sub_sq_integrable
    H hH_bdd hH_nn 0 t ht
  have hupper : Integrable (fun ω =>
      2 * (S.stochasticIntegral_at W.toBrownianMotion t ω) ^ 2 +
      2 * (H.integralAgainst (I.approximantIntegrator 0) t ω -
        H.integralAgainst I.integrator t ω) ^ 2) μ :=
    (hS_sq.const_mul 2).add (hdiff.const_mul 2)
  apply hupper.mono'
    ((I.integralAgainst_aestronglyMeasurable H hH_nn t ht).pow 2)
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hS : S.stochasticIntegral_at W.toBrownianMotion t ω =
      H.integralAgainst (I.approximantIntegrator 0) t ω := by
    simpa only [S, K, StochasticIntegral.approximantIntegrator] using
      H.mergedProductProcess_stochasticIntegral_at K W.toBrownianMotion t ω
  rw [hS]
  change (H.integralAgainst I.integrator t ω) ^ 2 ≤
    2 * (H.integralAgainst (I.approximantIntegrator 0) t ω) ^ 2 +
      2 * (H.integralAgainst (I.approximantIntegrator 0) t ω -
        H.integralAgainst I.integrator t ω) ^ 2
  nlinarith [sq_nonneg
    (2 * H.integralAgainst (I.approximantIntegrator 0) t ω -
      H.integralAgainst I.integrator t ω)]

end StochasticIntegral

/-- The elementary predictable approximation data at one terminal time.

This is the textbook `L²` construction certificate: the same elementary
processes converge both after stochastic integration and as integrands on
`[0,t] × Ω`. -/
structure ElementaryL2Approximation (F : Filtration Ω ℝ) (μ : Measure Ω)
    (W : BrownianMotionOn F μ) (integrand process : ℝ → Ω → ℝ)
    (t : ℝ) where
  approximants : ℕ → SimpleProcess F
  adapted : ∀ n i, @Measurable Ω ℝ
    (W.toBrownianMotion.F.σ_algebra ((approximants n).times i)) _
    ((approximants n).values i)
  bounded : ∀ n i, ∃ C : ℝ, ∀ ω, |(approximants n).values i ω| ≤ C
  times_nonneg : ∀ n i, 0 ≤ (approximants n).times i
  integral_L2_tendsto :
    Filter.Tendsto
      (fun n => ∫ ω,
        ((approximants n).stochasticIntegral_at W.toBrownianMotion t ω -
          process t ω) ^ 2 ∂μ)
      Filter.atTop (nhds 0)
  integrand_L2_tendsto :
    Filter.Tendsto
      (fun n => ∫ ω, ∫ s in Set.Icc 0 t,
        ((approximants n).valueAtTime s ω - integrand s ω) ^ 2
        ∂volume ∂μ)
      Filter.atTop (nhds 0)
  integral_error_integrable : ∀ n, Integrable (fun ω =>
    ((approximants n).stochasticIntegral_at W.toBrownianMotion t ω -
      process t ω) ^ 2) μ
  integrand_error_integrable : ∀ n, Integrable (fun p : ℝ × Ω =>
    ((approximants n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2)
    ((volume.restrict (Set.Icc 0 t)).prod μ)

/-- A textbook Itô integral, defined pointwise in time by `L²` completion of
bounded elementary predictable integrals.

Unlike the stronger implementation certificate `StochasticIntegral`, the
approximating sequence may depend on the terminal time. This is the standard
pointwise construction and is closed under `L²` limits. -/
structure TextbookStochasticIntegral (F : Filtration Ω ℝ) (μ : Measure Ω)
    (W : BrownianMotionOn F μ) (integrand : ℝ → Ω → ℝ) where
  process : ℝ → Ω → ℝ
  approximation : ∀ t, 0 ≤ t →
    ElementaryL2Approximation F μ W integrand process t

namespace TextbookStochasticIntegral

variable {F : Filtration Ω ℝ} {W : BrownianMotionOn F μ}
  {integrand : ℝ → Ω → ℝ}

/-- Itô isometry for the difference of two bounded elementary integrands. -/
private theorem simpleIntegral_sub_sq_eq
    [IsProbabilityMeasure μ]
    (H K : SimpleProcess F)
    (hH_adapted : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.toBrownianMotion.F.σ_algebra (H.times i)) _ (H.values i))
    (hK_adapted : ∀ i : Fin K.n,
      @Measurable Ω ℝ (W.toBrownianMotion.F.σ_algebra (K.times i)) _ (K.values i))
    (hH_bdd : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C)
    (hK_bdd : ∀ i : Fin K.n, ∃ C : ℝ, ∀ ω, |K.values i ω| ≤ C)
    (hH_nn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (hK_nn : ∀ i : Fin K.n, 0 ≤ K.times i)
    (t : ℝ) (ht : 0 ≤ t) :
    ∫ ω, (H.stochasticIntegral_at W.toBrownianMotion t ω -
      K.stochasticIntegral_at W.toBrownianMotion t ω) ^ 2 ∂μ =
    ∫ ω, ∫ s in Set.Icc 0 t,
      (H.valueAtTime s ω - K.valueAtTime s ω) ^ 2 ∂volume ∂μ := by
  let D := H.mergedProcess K 1 (-1)
  have hD_adapted : ∀ i : Fin D.n,
      @Measurable Ω ℝ
        (W.toBrownianMotion.F.σ_algebra (D.times i)) _ (D.values i) := by
    intro i
    exact (measurable_const.mul
      (H.valueAtTime_measurable_filtration _ hH_adapted)).add
      (measurable_const.mul
        (K.valueAtTime_measurable_filtration _ hK_adapted))
  have hD_bdd : ∀ i : Fin D.n, ∃ C : ℝ, ∀ ω, |D.values i ω| ≤ C := by
    intro i
    obtain ⟨CH, hCH⟩ := H.valueAtTime_bounded _ hH_bdd
    obtain ⟨CK, hCK⟩ := K.valueAtTime_bounded _ hK_bdd
    refine ⟨CH + CK, fun ω => ?_⟩
    change |1 * H.valueAtTime _ ω + (-1) * K.valueAtTime _ ω| ≤ CH + CK
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact (abs_sub _ _).trans (add_le_add (hCH ω) (hCK ω))
  have hD_nn : ∀ i : Fin D.n, 0 ≤ D.times i := by
    intro i
    have hmem := SimpleProcess.mergedProcess_times_mem H K 1 (-1) i
    simp only [SimpleProcess.mergedFinset, Finset.mem_union,
      SimpleProcess.partitionFinset, Finset.mem_image, Finset.mem_univ,
      true_and] at hmem
    rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj]
      exact hH_nn j
    · rw [← hj]
      exact hK_nn j
  have hiso := SimpleProcess.isometry_at D W.toBrownianMotion
    hD_adapted hD_bdd hD_nn t ht
  simpa only [D, SimpleProcess.mergedProcess_integral_eq,
    SimpleProcess.mergedProcess_valueAtTime_linear, one_mul, neg_one_mul,
    ← sub_eq_add_neg] using hiso

/-- Product-space integrability of an approximation error restricts from
`[0,t]` to every smaller interval `[0,s]`. -/
private theorem integrandError_integrable_of_le
    [SFinite μ] {process : ℝ → Ω → ℝ}
    (Q : ElementaryL2Approximation F μ W integrand process t)
    {s : ℝ} (hst : s ≤ t) (n : ℕ) :
    Integrable (fun p : ℝ × Ω =>
      ((Q.approximants n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2)
      ((volume.restrict (Set.Icc 0 s)).prod μ) := by
  let g : ℝ × Ω → ℝ := fun p =>
    ((Q.approximants n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2
  have hg := Q.integrand_error_integrable n
  have hconv : ∀ u : ℝ, (volume.restrict (Set.Icc 0 u)).prod μ =
      (volume.prod μ).restrict (Set.Icc 0 u ×ˢ Set.univ) := fun u => by
    conv_lhs =>
      rw [show μ = μ.restrict Set.univ from Measure.restrict_univ.symm]
    exact Measure.prod_restrict (Set.Icc 0 u) Set.univ
  rw [hconv] at hg ⊢
  exact hg.mono_measure (Measure.restrict_mono
    (Set.prod_mono (Set.Icc_subset_Icc_right hst) le_rfl) le_rfl)

/-- The integrand approximation on `[0,t]` also converges on `[0,s]` for
`0 ≤ s ≤ t`. -/
private theorem integrand_L2_tendsto_of_le
    [SFinite μ] {process : ℝ → Ω → ℝ}
    (Q : ElementaryL2Approximation F μ W integrand process t)
    {s : ℝ} (_hs : 0 ≤ s) (hst : s ≤ t) :
    Filter.Tendsto
      (fun n => ∫ ω, ∫ u in Set.Icc 0 s,
        ((Q.approximants n).valueAtTime u ω - integrand u ω) ^ 2
        ∂volume ∂μ)
      Filter.atTop (nhds 0) := by
  apply squeeze_zero
  · exact fun n => integral_nonneg fun ω =>
      integral_nonneg fun u => sq_nonneg _
  · intro n
    have hs_int := integrandError_integrable_of_le Q hst n
    have ht_int := Q.integrand_error_integrable n
    let g : ℝ × Ω → ℝ := fun p =>
      ((Q.approximants n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2
    have hconv : ∀ u : ℝ, (volume.restrict (Set.Icc 0 u)).prod μ =
        (volume.prod μ).restrict (Set.Icc 0 u ×ˢ Set.univ) := fun u => by
      conv_lhs =>
        rw [show μ = μ.restrict Set.univ from Measure.restrict_univ.symm]
      exact Measure.prod_restrict (Set.Icc 0 u) Set.univ
    have hmeasure :
        (volume.restrict (Set.Icc 0 s)).prod μ ≤
          (volume.restrict (Set.Icc 0 t)).prod μ := by
      rw [hconv s, hconv t]
      exact Measure.restrict_mono
        (Set.prod_mono (Set.Icc_subset_Icc_right hst) le_rfl) le_rfl
    have hmono :
        ∫ p, g p ∂((volume.restrict (Set.Icc 0 s)).prod μ) ≤
        ∫ p, g p ∂((volume.restrict (Set.Icc 0 t)).prod μ) := by
      exact integral_mono_measure hmeasure
        (ae_of_all _ fun p => sq_nonneg _) ht_int
    calc
      ∫ ω, ∫ u in Set.Icc 0 s,
          ((Q.approximants n).valueAtTime u ω - integrand u ω) ^ 2
          ∂volume ∂μ
          = ∫ p, g p ∂((volume.restrict (Set.Icc 0 s)).prod μ) :=
            (integral_prod_symm _ hs_int).symm
      _ ≤ ∫ p, g p ∂((volume.restrict (Set.Icc 0 t)).prod μ) := hmono
      _ = ∫ ω, ∫ u in Set.Icc 0 t,
          ((Q.approximants n).valueAtTime u ω - integrand u ω) ^ 2
          ∂volume ∂μ :=
            integral_prod_symm _ ht_int
  · exact Q.integrand_L2_tendsto

/-- A pointwise textbook stochastic integral is coherent across terminal
times: approximants chosen for `[0,t]` converge to the same process at every
earlier time `s ≤ t`. -/
theorem integral_L2_tendsto_of_le
    [IsProbabilityMeasure μ]
    (I : TextbookStochasticIntegral F μ W integrand)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Filter.Tendsto
      (fun n => ∫ ω,
        (((I.approximation t (hs.trans hst)).approximants n).stochasticIntegral_at
            W.toBrownianMotion s ω -
          I.process s ω) ^ 2 ∂μ)
      Filter.atTop (nhds 0) := by
  let Qt := I.approximation t (hs.trans hst)
  let Qs := I.approximation s hs
  let A : ℕ → SimpleProcess F := Qt.approximants
  let B : ℕ → SimpleProcess F := Qs.approximants
  let ε : ℕ → ℝ := fun n => ∫ ω, ∫ u in Set.Icc 0 s,
    ((A n).valueAtTime u ω - (B n).valueAtTime u ω) ^ 2 ∂volume ∂μ
  have hAt_int : ∀ n, Integrable (fun p : ℝ × Ω =>
      ((A n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2)
      ((volume.restrict (Set.Icc 0 s)).prod μ) :=
    fun n => integrandError_integrable_of_le Qt hst n
  have hBs_int : ∀ n, Integrable (fun p : ℝ × Ω =>
      ((B n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2)
      ((volume.restrict (Set.Icc 0 s)).prod μ) :=
    Qs.integrand_error_integrable
  have hAB_int : ∀ n, Integrable (fun p : ℝ × Ω =>
      ((A n).valueAtTime p.1 p.2 - (B n).valueAtTime p.1 p.2) ^ 2)
      ((volume.restrict (Set.Icc 0 s)).prod μ) := by
    intro n
    exact sq_sub_integrable_of_sq_sub_integrable
      (hAt_int n)
      (by
        convert hBs_int n using 1
        ext p
        ring)
      (((A n).valueAtTime_jointly_measurable.sub
        (B n).valueAtTime_jointly_measurable).pow_const 2
        |>.aestronglyMeasurable)
  have hε : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    apply squeeze_zero
    · exact fun n => integral_nonneg fun ω =>
        integral_nonneg fun u => sq_nonneg _
    · intro n
      have hupper : Integrable (fun p : ℝ × Ω =>
          2 * ((A n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2 +
          2 * ((B n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2)
          ((volume.restrict (Set.Icc 0 s)).prod μ) :=
        ((hAt_int n).const_mul 2).add ((hBs_int n).const_mul 2)
      change (∫ ω, ∫ u in Set.Icc 0 s,
        ((A n).valueAtTime u ω - (B n).valueAtTime u ω) ^ 2
        ∂volume ∂μ) ≤ _
      calc
        ∫ ω, ∫ u in Set.Icc 0 s,
            ((A n).valueAtTime u ω - (B n).valueAtTime u ω) ^ 2
            ∂volume ∂μ
            = ∫ p : ℝ × Ω,
            ((A n).valueAtTime p.1 p.2 - (B n).valueAtTime p.1 p.2) ^ 2
            ∂((volume.restrict (Set.Icc 0 s)).prod μ) :=
              (integral_prod_symm _ (hAB_int n)).symm
        _ ≤ ∫ p : ℝ × Ω,
                (2 * ((A n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2 +
                 2 * ((B n).valueAtTime p.1 p.2 - integrand p.1 p.2) ^ 2)
                ∂((volume.restrict (Set.Icc 0 s)).prod μ) := by
              exact integral_mono_of_nonneg
                (ae_of_all _ fun p => sq_nonneg _) hupper
                (ae_of_all _ fun p => by
                  nlinarith [sq_nonneg
                    (((A n).valueAtTime p.1 p.2 - integrand p.1 p.2) +
                     ((B n).valueAtTime p.1 p.2 - integrand p.1 p.2))])
        _ = 2 * (∫ ω, ∫ u in Set.Icc 0 s,
              ((A n).valueAtTime u ω - integrand u ω) ^ 2 ∂volume ∂μ) +
            2 * (∫ ω, ∫ u in Set.Icc 0 s,
              ((B n).valueAtTime u ω - integrand u ω) ^ 2 ∂volume ∂μ) := by
              rw [integral_add, integral_const_mul, integral_const_mul,
                integral_prod_symm _ (hAt_int n),
                integral_prod_symm _ (hBs_int n)]
              exact (hAt_int n).const_mul 2
              exact (hBs_int n).const_mul 2
    · simpa only [mul_zero, add_zero] using
        ((integrand_L2_tendsto_of_le Qt hs hst).const_mul 2).add
          (Qs.integrand_L2_tendsto.const_mul 2)
  have hAB_sq : ∀ n, Integrable (fun ω =>
      ((A n).stochasticIntegral_at W.toBrownianMotion s ω -
        (B n).stochasticIntegral_at W.toBrownianMotion s ω) ^ 2) μ := by
    intro n
    have hA_sq := SimpleProcess.stochasticIntegral_at_sub_sq_integrable
      (A n) W.toBrownianMotion (Qt.adapted n) (Qt.bounded n)
      (Qt.times_nonneg n) (fun _ => 0) (integrable_const 0) (by simp) s hs
    have hB_sq := SimpleProcess.stochasticIntegral_at_sub_sq_integrable
      (B n) W.toBrownianMotion (Qs.adapted n) (Qs.bounded n)
      (Qs.times_nonneg n) (fun _ => 0) (integrable_const 0) (by simp) s hs
    have hA_int := SimpleProcess.stochasticIntegral_at_integrable
      (A n) W.toBrownianMotion (Qt.adapted n) (Qt.bounded n)
      (Qt.times_nonneg n) s hs
    have hB_int := SimpleProcess.stochasticIntegral_at_integrable
      (B n) W.toBrownianMotion (Qs.adapted n) (Qs.bounded n)
      (Qs.times_nonneg n) s hs
    simp only [sub_zero] at hA_sq hB_sq
    apply ((hA_sq.const_mul 2).add (hB_sq.const_mul 2)).mono'
      ((hA_int.aestronglyMeasurable.sub hB_int.aestronglyMeasurable).pow 2)
    filter_upwards with ω
    simp only [Pi.add_apply]
    change ‖((A n).stochasticIntegral_at W.toBrownianMotion s ω -
      (B n).stochasticIntegral_at W.toBrownianMotion s ω) ^ 2‖ ≤
      2 * (A n).stochasticIntegral_at W.toBrownianMotion s ω ^ 2 +
      2 * (B n).stochasticIntegral_at W.toBrownianMotion s ω ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg
      ((A n).stochasticIntegral_at W.toBrownianMotion s ω +
       (B n).stochasticIntegral_at W.toBrownianMotion s ω)]
  apply L2_tendsto_of_diagonal_bound hAB_sq
    Qs.integral_error_integrable
    (fun n => ?_) hε Qs.integral_L2_tendsto
  rw [simpleIntegral_sub_sq_eq (A n) (B n)
    (Qt.adapted n) (Qs.adapted n) (Qt.bounded n) (Qs.bounded n)
    (Qt.times_nonneg n) (Qs.times_nonneg n) s hs]

/-- Every textbook stochastic integral has the martingale set-integral
property once its process is known to be integrable and square-integrable. -/
theorem martingale_setIntegral
    [IsProbabilityMeasure μ]
    (I : TextbookStochasticIntegral F μ W integrand)
    (hprocess_int : ∀ t, 0 ≤ t → Integrable (I.process t) μ)
    (hprocess_sq : ∀ t, 0 ≤ t →
      Integrable (fun ω => (I.process t ω) ^ 2) μ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F.σ_algebra s] A) :
    ∫ ω in A, I.process t ω ∂μ = ∫ ω in A, I.process s ω ∂μ := by
  let Q := I.approximation t (hs.trans hst)
  exact martingale_setIntegral_eq_of_L2_limit
    (hprocess_int s hs) (hprocess_int t (hs.trans hst))
    (fun n => SimpleProcess.stochasticIntegral_at_integrable
      (Q.approximants n) W.toBrownianMotion (Q.adapted n)
      (Q.bounded n) (Q.times_nonneg n) s hs)
    (fun n => SimpleProcess.stochasticIntegral_at_integrable
      (Q.approximants n) W.toBrownianMotion (Q.adapted n)
      (Q.bounded n) (Q.times_nonneg n) t (hs.trans hst))
    (fun n => SimpleProcess.stochasticIntegral_at_sub_sq_integrable
      (Q.approximants n) W.toBrownianMotion (Q.adapted n)
      (Q.bounded n) (Q.times_nonneg n)
      (I.process s) (hprocess_int s hs) (hprocess_sq s hs) s hs)
    (fun n => SimpleProcess.stochasticIntegral_at_sub_sq_integrable
      (Q.approximants n) W.toBrownianMotion (Q.adapted n)
      (Q.bounded n) (Q.times_nonneg n)
      (I.process t) (hprocess_int t (hs.trans hst))
      (hprocess_sq t (hs.trans hst)) t (hs.trans hst))
    (I.integral_L2_tendsto_of_le hs hst)
    Q.integral_L2_tendsto
    (F.le_ambient s A hA)
    (fun n => SimpleProcess.stochasticIntegral_at_martingale
      (Q.approximants n) W.toBrownianMotion (Q.adapted n)
      (Q.bounded n) (Q.times_nonneg n) s t hs hst A
      (by simpa only [W.filtration_eq] using hA))

/-- Diagonal closure of textbook stochastic-integral approximations at one
terminal time. The inner integrals may use different elementary sequences;
the construction selects one sufficiently accurate term from each sequence. -/
noncomputable def approximationOfL2Limit
    [IsProbabilityMeasure μ]
    (W : BrownianMotionOn F μ)
    (t : ℝ) (ht : 0 ≤ t)
    (K : ℕ → ℝ → Ω → ℝ)
    (J : ∀ n, TextbookStochasticIntegral F μ W (K n))
    (target : ItoIntegrand F μ)
    (process : ℝ → Ω → ℝ)
    (hprocess_aesm : AEStronglyMeasurable (process t) μ)
    (hprocess_sq : Integrable (fun ω => (process t ω) ^ 2) μ)
    (hprocess_error : ∀ n,
      Integrable (fun ω => ((J n).process t ω - process t ω) ^ 2) μ)
    (hintegrand_error : ∀ n,
      Integrable (fun p : ℝ × Ω =>
        (K n p.1 p.2 - target.process p.1 p.2) ^ 2)
        ((volume.restrict (Set.Icc 0 t)).prod μ))
    (hprocess_tendsto :
      Filter.Tendsto
        (fun n => ∫ ω, ((J n).process t ω - process t ω) ^ 2 ∂μ)
        Filter.atTop (nhds 0))
    (hintegrand_tendsto :
      Filter.Tendsto
        (fun n => ∫ ω, ∫ s in Set.Icc 0 t,
          (K n s ω - target.process s ω) ^ 2 ∂volume ∂μ)
        Filter.atTop (nhds 0)) :
    ElementaryL2Approximation F μ W target.process process t := by
  let Q : ∀ n, ElementaryL2Approximation F μ W (K n) (J n).process t :=
    fun n => (J n).approximation t ht
  let A : ℕ → ℕ → SimpleProcess F := fun n => (Q n).approximants
  let ε : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hε_pos : ∀ n, 0 < ε n := fun n => by
    simp only [ε]
    positivity
  have hselect : ∀ n, ∃ m,
      (∫ ω,
        ((A n m).stochasticIntegral_at W.toBrownianMotion t ω -
          (J n).process t ω) ^ 2 ∂μ) < ε n ∧
      (∫ ω, ∫ s in Set.Icc 0 t,
        ((A n m).valueAtTime s ω - K n s ω) ^ 2
        ∂volume ∂μ) < ε n := by
    intro n
    obtain ⟨mp, hmp⟩ :=
      (Metric.tendsto_atTop.mp (Q n).integral_L2_tendsto)
        (ε n) (hε_pos n)
    obtain ⟨mi, hmi⟩ :=
      (Metric.tendsto_atTop.mp (Q n).integrand_L2_tendsto)
        (ε n) (hε_pos n)
    refine ⟨max mp mi, ?_, ?_⟩
    · have h := hmp (max mp mi) (le_max_left _ _)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at h
      exact h
    · have h := hmi (max mp mi) (le_max_right _ _)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun ω =>
          integral_nonneg fun s => sq_nonneg _)] at h
      exact h
  let m : ℕ → ℕ := fun n => Classical.choose (hselect n)
  let B : ℕ → SimpleProcess F := fun n => A n (m n)
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    simpa only [ε] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hinner_process : ∀ n, Integrable (fun ω =>
      ((B n).stochasticIntegral_at W.toBrownianMotion t ω -
        (J n).process t ω) ^ 2) μ := by
    intro n
    simpa only [B, A] using (Q n).integral_error_integrable (m n)
  have hinner_integrand : ∀ n, Integrable (fun p : ℝ × Ω =>
      ((B n).valueAtTime p.1 p.2 - K n p.1 p.2) ^ 2)
      ((volume.restrict (Set.Icc 0 t)).prod μ) := by
    intro n
    simpa only [B, A] using (Q n).integrand_error_integrable (m n)
  have hfinal_integrand : ∀ n, Integrable (fun p : ℝ × Ω =>
      ((B n).valueAtTime p.1 p.2 - target.process p.1 p.2) ^ 2)
      ((volume.restrict (Set.Icc 0 t)).prod μ) := by
    intro n
    exact sq_sub_integrable_of_sq_sub_integrable
      (hinner_integrand n) (hintegrand_error n)
      (((B n).valueAtTime_jointly_measurable.sub
        target.jointly_measurable).pow_const 2).aestronglyMeasurable
  have hprocess_integrable : Integrable (process t) μ := by
    refine (hprocess_sq.add (integrable_const 1)).mono'
      hprocess_aesm ?_
    filter_upwards with ω
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|process t ω| - 1),
      sq_abs (process t ω), abs_nonneg (process t ω)]
  refine {
    approximants := B
    adapted := fun n => (Q n).adapted (m n)
    bounded := fun n => (Q n).bounded (m n)
    times_nonneg := fun n => (Q n).times_nonneg (m n)
    integral_L2_tendsto := ?_
    integrand_L2_tendsto := ?_
    integral_error_integrable := ?_
    integrand_error_integrable := hfinal_integrand
  }
  · apply L2_tendsto_of_diagonal_bound
      hinner_process hprocess_error
      (fun n => (Classical.choose_spec (hselect n)).1.le)
      hε_tendsto hprocess_tendsto
  · let ν := (volume.restrict (Set.Icc 0 t)).prod μ
    have hinner_bound : ∀ n,
        ∫ p : ℝ × Ω,
          ((B n).valueAtTime p.1 p.2 - K n p.1 p.2) ^ 2 ∂ν ≤ ε n := by
      intro n
      rw [integral_prod_symm _ (hinner_integrand n)]
      exact (Classical.choose_spec (hselect n)).2.le
    have houter_prod : Filter.Tendsto
        (fun n => ∫ p : ℝ × Ω,
          (K n p.1 p.2 - target.process p.1 p.2) ^ 2 ∂ν)
        Filter.atTop (nhds 0) := by
      have heq :
          (fun n => ∫ p : ℝ × Ω,
            (K n p.1 p.2 - target.process p.1 p.2) ^ 2 ∂ν) =
          (fun n => ∫ ω, ∫ s in Set.Icc 0 t,
            (K n s ω - target.process s ω) ^ 2 ∂volume ∂μ) := by
        funext n
        exact integral_prod_symm _ (hintegrand_error n)
      rw [heq]
      exact hintegrand_tendsto
    have htotal_prod : Filter.Tendsto
        (fun n => ∫ p : ℝ × Ω,
          ((B n).valueAtTime p.1 p.2 -
            target.process p.1 p.2) ^ 2 ∂ν)
        Filter.atTop (nhds 0) :=
      L2_tendsto_of_diagonal_bound
        hinner_integrand hintegrand_error hinner_bound
        hε_tendsto houter_prod
    have heq :
        (fun n => ∫ ω, ∫ s in Set.Icc 0 t,
          ((B n).valueAtTime s ω - target.process s ω) ^ 2
          ∂volume ∂μ) =
        (fun n => ∫ p : ℝ × Ω,
          ((B n).valueAtTime p.1 p.2 -
            target.process p.1 p.2) ^ 2 ∂ν) := by
      funext n
      exact (integral_prod_symm _ (hfinal_integrand n)).symm
    rw [heq]
    exact htotal_prod
  · intro n
    exact SimpleProcess.stochasticIntegral_at_sub_sq_integrable
      (B n) W.toBrownianMotion ((Q n).adapted (m n))
      ((Q n).bounded (m n)) ((Q n).times_nonneg (m n))
      (process t) hprocess_integrable hprocess_sq t ht

/-- A strong global stochastic-integral construction is, in particular, a
textbook pointwise `L²` stochastic integral. -/
noncomputable def ofStochasticIntegral {σ : ItoIntegrand F μ}
    [IsProbabilityMeasure μ]
    (I : StochasticIntegral F μ W σ) :
    TextbookStochasticIntegral F μ W σ.process where
  process := I.process
  approximation := by
    intro t ht
    refine {
      approximants := fun n => (I.approximants n).toSimpleProcess
      adapted := ?_
      bounded := ?_
      times_nonneg := ?_
      integral_L2_tendsto := ?_
      integrand_L2_tendsto := ?_
      integral_error_integrable := ?_
      integrand_error_integrable := ?_
    }
    · intro n i
      simpa only [W.filtration_eq] using
        (I.approximants n).toSimpleProcess_adapted i
    · exact fun n => (I.approximants n).toSimpleProcess_bounded
    · exact fun n => (I.approximants n).toSimpleProcess_times_nonneg
    · simpa [ElementaryPredictableProcess.stochasticIntegral_at] using
        I.integral_L2_tendsto t ht
    · simpa [ElementaryPredictableProcess.valueAtTime] using
        I.integrand_L2_tendsto t ht
    · exact fun n => I.approximant_sub_process_sq_integrable n t ht
    · intro n
      obtain ⟨Cn, _, hCn⟩ :=
        (I.approximants n).toSimpleProcess.valueAtTime_uniform_bounded
          (I.approximants n).toSimpleProcess_bounded
      simpa [ElementaryPredictableProcess.valueAtTime] using
        diff_sq_integrable_prod
          (SimpleProcess.valueAtTime_jointly_measurable
            (I.approximants n).toSimpleProcess)
          σ.jointly_measurable ⟨Cn, hCn⟩
          (σ.locally_square_integrable t ht)

/-- Elementary stochastic associativity lifted through the defining
approximations of the inner Itô integral. -/
noncomputable def ofElementaryMultiplier
    [IsProbabilityMeasure μ] {σ : ItoIntegrand F μ}
    (I : StochasticIntegral F μ W σ)
    (H : SimpleProcess F)
    (hH : H.IsBrownianElementary W.toBrownianMotion) :
    TextbookStochasticIntegral F μ W
      (fun t ω => H.valueAtTime t ω * σ.process t ω) where
  process := fun t ω => H.integralAgainst I.integrator t ω
  approximation := by
    intro t ht
    let approx : ℕ → SimpleProcess F := fun n =>
      H.mergedProductProcess (I.approximants n).toSimpleProcess
    let base : ℕ → ℝ → Ω → ℝ := fun n =>
      (I.approximants n).toSimpleProcess.valueAtTime
    have hbase_int : ∀ n, Integrable (fun p : ℝ × Ω =>
        (base n p.1 p.2 - σ.process p.1 p.2) ^ 2)
        ((volume.restrict (Set.Icc 0 t)).prod μ) := by
      intro n
      obtain ⟨Cn, _, hCn⟩ :=
        (I.approximants n).toSimpleProcess.valueAtTime_uniform_bounded
          (I.approximants n).toSimpleProcess_bounded
      exact diff_sq_integrable_prod
        (SimpleProcess.valueAtTime_jointly_measurable
          (I.approximants n).toSimpleProcess)
        σ.jointly_measurable ⟨Cn, hCn⟩
        (σ.locally_square_integrable t ht)
    have hmult := bounded_multiplier_L2 (μ := μ) (t := t)
      (h := H.valueAtTime) (g := σ.process) (F := base)
      H.valueAtTime_jointly_measurable σ.jointly_measurable
      (fun n => (I.approximants n).toSimpleProcess.valueAtTime_jointly_measurable)
      (by
        obtain ⟨C, _, hC⟩ := H.valueAtTime_uniform_bounded hH.bounded
        exact ⟨C, hC⟩)
      hbase_int
      (by
        simpa only [base, ElementaryPredictableProcess.valueAtTime] using
          I.integrand_L2_tendsto t ht)
    refine {
      approximants := approx
      adapted := ?_
      bounded := ?_
      times_nonneg := ?_
      integral_L2_tendsto := ?_
      integrand_L2_tendsto := ?_
      integral_error_integrable := ?_
      integrand_error_integrable := ?_
    }
    · intro n
      exact H.mergedProductProcess_adapted_BM
        (I.approximants n).toSimpleProcess W.toBrownianMotion
        hH.adapted (fun i => by
          simpa only [W.filtration_eq] using
            (I.approximants n).toSimpleProcess_adapted i)
    · intro n
      exact H.mergedProductProcess_bounded
        (I.approximants n).toSimpleProcess hH.bounded
        (I.approximants n).toSimpleProcess_bounded
    · intro n
      exact H.mergedProductProcess_nonneg_times
        (I.approximants n).toSimpleProcess hH.times_nonneg
        (I.approximants n).toSimpleProcess_times_nonneg
    · have hconv := I.integralAgainst_approximants_L2_tendsto
        H hH.bounded hH.times_nonneg t ht
      simpa only [approx, StochasticIntegral.approximantIntegrator,
        SimpleProcess.mergedProductProcess_stochasticIntegral_at] using hconv
    · simpa only [approx, base,
        SimpleProcess.mergedProductProcess_valueAtTime] using hmult.2
    · intro n
      simpa only [approx, StochasticIntegral.approximantIntegrator,
        SimpleProcess.mergedProductProcess_stochasticIntegral_at] using
        I.integralAgainst_approximant_sub_sq_integrable
          H hH.bounded hH.times_nonneg n t ht
    · intro n
      simpa only [approx, base,
        SimpleProcess.mergedProductProcess_valueAtTime] using hmult.1 n

end TextbookStochasticIntegral

/-- The left-point stochastic Riemann sum
`Σ H(tᵢ)(I_{tᵢ₊₁ ∧ t} - I_{tᵢ ∧ t})` on a uniform partition of `[0,T]`. -/
noncomputable def leftPointStochasticSum
    (integrator multiplier : ℝ → Ω → ℝ)
    (T : ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin (n + 1),
    multiplier (↑(i : ℕ) * T / ↑(n + 1)) ω *
      (integrator (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) t) ω -
       integrator (min (↑(i : ℕ) * T / ↑(n + 1)) t) ω)

/-- A real-valued Itô process on nonnegative time. -/
structure ItoProcess (F : Filtration Ω ℝ) (μ : Measure Ω) where
  process : ℝ → Ω → ℝ
  drift : DriftProcess F μ
  diffusion : ItoIntegrand F μ
  brownian : BrownianMotionOn F μ
  stochasticIntegral : StochasticIntegral F μ brownian diffusion
  decomposition : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ,
    process t ω = process 0 ω +
      (∫ s in Set.Icc 0 t, drift.process s ω ∂volume) +
      stochasticIntegral.process t ω
  progressive : MeasureTheory.ProgMeasurable F process
  jointly_measurable : Measurable (Function.uncurry process)

namespace ItoProcess

variable {F : Filtration Ω ℝ}

/-- Progressive measurability implies adaptedness of the state process. -/
theorem adapted (X : ItoProcess F μ) : MeasureTheory.StronglyAdapted F X.process :=
  X.progressive.stronglyAdapted

/-- Convert a textbook Itô process to the proof-oriented implementation
structure. The extra arguments are proof regularity assumptions required only
by that older structure; bounded diffusion supplies its everywhere pathwise
square-integrability field. -/
noncomputable def toModel [SFinite μ] (X : ItoProcess F μ)
    (hσ : ∃ C : ℝ, ∀ t ω, |X.diffusion.process t ω| ≤ C)
    (hcontinuous : ∀ᵐ ω ∂μ, Continuous (fun t => X.process t ω))
    (husual : F.usualConditions μ) :
    ItoProcessModel F μ where
  process := X.process
  drift := X.drift.process
  diffusion := X.diffusion.process
  BM := X.brownian.toBrownianMotion
  stoch_integral := X.stochasticIntegral.process
  stoch_integral_is_L2_limit := by
    refine ⟨fun n => (X.stochasticIntegral.approximants n).toSimpleProcess,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n i
      exact X.stochasticIntegral.approximants n |>.toSimpleProcess_adapted i
    · intro n i
      exact X.stochasticIntegral.approximants n |>.toSimpleProcess_bounded i
    · intro n i
      exact X.stochasticIntegral.approximants n |>.toSimpleProcess_times_nonneg i
    · intro t ht
      simpa [ElementaryPredictableProcess.stochasticIntegral_at] using
        X.stochasticIntegral.integral_L2_tendsto t ht
    · intro t ht
      simpa [ElementaryPredictableProcess.stochasticIntegral_at] using
        X.stochasticIntegral.isometry_tendsto t ht
    · intro t ht
      simpa [ElementaryPredictableProcess.valueAtTime] using
        X.stochasticIntegral.integrand_L2_tendsto t ht
    · intro t ht
      simpa [ElementaryPredictableProcess.stochasticIntegral_at] using
        X.stochasticIntegral.ae_tendsto t ht
  integral_form := X.decomposition
  process_adapted := fun t => (X.adapted t).measurable
  drift_time_integrable := X.drift.locally_integrable
  drift_adapted := X.drift.adapted
  drift_jointly_measurable := X.drift.jointly_measurable
  diffusion_adapted := X.diffusion.adapted
  diffusion_jointly_measurable := X.diffusion.jointly_measurable
  diffusion_sq_time_integrable := by
    obtain ⟨C, hC⟩ := hσ
    intro ω t ht
    have hfinite : volume (Set.Icc (0 : ℝ) t) ≠ ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    exact (integrableOn_const hfinite :
      IntegrableOn (fun _ : ℝ => C ^ 2) (Set.Icc 0 t) volume).mono'
      ((X.diffusion.jointly_measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun s => by
        simp only [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC s ω) 2)
  diffusion_sq_integral_integrable := X.diffusion.squareIntegral_integrable
  F_le_BM_F := by
    intro t
    rw [X.brownian.filtration_eq]
  BM_adapted_to_F := X.brownian.adapted
  usual_conditions := husual
  process_continuous := hcontinuous

end ItoProcess

end SPDE
