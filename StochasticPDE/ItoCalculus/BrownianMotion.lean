/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.Basic
import StochasticPDE.ItoCalculus.Probability
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Brownian Motion

This file defines standard Brownian motion and proves its key properties
needed for the Itô formula proof.

## Main Definitions

* `BrownianMotion` — standard Brownian motion relative to a filtration
* `NaturalBrownianMotion` — Brownian motion with its natural filtration

## Main Results

* `BrownianMotion.is_martingale` — BM is a martingale
* `BrownianMotion.quadraticVariation` — the bracket certificate `[W]_t = t`
* `BrownianMotion.quadratic_variation_compensator` — W²_t - t is a martingale

## References

* Karatzas, Shreve, "Brownian Motion and Stochastic Calculus"
-/

namespace SPDE

open MeasureTheory ProbabilityTheory SPDE.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Brownian Motion -/

/-- Standard Brownian motion (Wiener process) relative to a filtration.

    A process W : [0, ∞) × Ω → ℝ satisfying:
    1. W_0 = 0 a.s.
    2. Continuous sample paths a.s.
    3. Independent increments: for 0 ≤ s < t, the increment W_t - W_s is
       independent of the σ-algebra F_s
    4. Gaussian increments: W_t - W_s ~ N(0, t-s) for 0 ≤ s ≤ t -/
structure BrownianMotion (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  F : Filtration Ω ℝ
  toAdapted : AdaptedProcess F ℝ
  initial : ∀ᵐ ω ∂μ, toAdapted.process 0 ω = 0
  continuous_paths : ∀ᵐ ω ∂μ, Continuous (fun t => toAdapted.process t ω)
  independent_increments : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    Indep (F.σ_algebra s) (MeasurableSpace.comap (fun ω => toAdapted.process t ω - toAdapted.process s ω) inferInstance) μ
  gaussian_increments : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    Probability.IsGaussian (fun ω => toAdapted.process t ω - toAdapted.process s ω) μ 0 (t - s)
  nonneg_time : ∀ t : ℝ, t ≤ 0 → ∀ᵐ ω ∂μ, toAdapted.process t ω = 0

/-- Brownian motion equipped specifically with its natural filtration.

Most stochastic-calculus theorems need only a Brownian motion relative to a
filtration, so `BrownianMotion` intentionally does not force naturality. -/
structure NaturalBrownianMotion (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    extends BrownianMotion Ω μ where
  natural_filtration :
    toBrownianMotion.F.IsNaturalFor toBrownianMotion.toAdapted.process

/-- Zero mean of increments -/
theorem BrownianMotion.increment_mean_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : BrownianMotion Ω μ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, (W.toAdapted.process t ω - W.toAdapted.process s ω) ∂μ = 0 :=
  (W.gaussian_increments s t hs hst).mean_eq

/-- For disjoint intervals [s₁,t₁] and [s₂,t₂] with t₁ ≤ s₂,
    the Brownian increments are independent. -/
def BrownianMotion.disjoint_independent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : BrownianMotion Ω μ) :
    ∀ s₁ t₁ s₂ t₂ : ℝ, 0 ≤ s₁ → s₁ ≤ t₁ → t₁ ≤ s₂ → s₂ ≤ t₂ →
    IndepFun (fun ω => W.toAdapted.process t₁ ω - W.toAdapted.process s₁ ω)
             (fun ω => W.toAdapted.process t₂ ω - W.toAdapted.process s₂ ω) μ := by
  intro s₁ t₁ s₂ t₂ hs₁ ht₁ hs₂ ht₂
  have hW_t1 : @Measurable Ω ℝ (W.F.σ_algebra s₂) _ (W.toAdapted.process t₁) :=
    (W.toAdapted.adapted t₁).mono (W.F.mono t₁ s₂ hs₂) le_rfl
  have hW_s1 : @Measurable Ω ℝ (W.F.σ_algebra s₂) _ (W.toAdapted.process s₁) :=
    (W.toAdapted.adapted s₁).mono (W.F.mono s₁ s₂ (le_trans ht₁ hs₂)) le_rfl
  have hincr1_meas : @Measurable Ω ℝ (W.F.σ_algebra s₂) _
      (fun ω => W.toAdapted.process t₁ ω - W.toAdapted.process s₁ ω) :=
    hW_t1.sub hW_s1
  have hs₂_pos : 0 ≤ s₂ := le_trans (le_trans hs₁ ht₁) hs₂
  have hindep := W.independent_increments s₂ t₂ hs₂_pos ht₂
  exact Probability.indepFun_of_measurable_and_indep hincr1_meas hindep

/-- Variance of increments -/
theorem BrownianMotion.increment_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : BrownianMotion Ω μ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, (W.toAdapted.process t ω - W.toAdapted.process s ω)^2 ∂μ = t - s := by
  have h := (W.gaussian_increments s t hs hst).variance_eq
  simp only [sub_zero] at h
  exact h

namespace BrownianMotion

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω}

/-- The process underlying Brownian motion -/
def process (W : BrownianMotion Ω μ) : ℝ → Ω → ℝ := W.toAdapted.process

/-- Brownian increments are integrable -/
theorem increment_integrable (W : BrownianMotion Ω μ) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω => W.toAdapted.process t ω - W.toAdapted.process s ω) μ :=
  (W.gaussian_increments s t hs hst).integrable

/-- Brownian increments are square-integrable -/
theorem increment_sq_integrable (W : BrownianMotion Ω μ) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω => (W.toAdapted.process t ω - W.toAdapted.process s ω)^2) μ :=
  (W.gaussian_increments s t hs hst).all_moments 2

/-- Brownian increments have all moments -/
theorem increment_all_moments (W : BrownianMotion Ω μ) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    Integrable (fun ω => (W.toAdapted.process t ω - W.toAdapted.process s ω)^n) μ :=
  (W.gaussian_increments s t hs hst).all_moments n

/-- Brownian motion is a martingale. -/
theorem is_martingale (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ] :
    ∃ M : Martingale W.F μ ℝ, M.process = W.process := by
  use {
    toAdapted := W.toAdapted
    integrable := fun t => by
      by_cases ht : t ≥ 0
      · have hgauss := W.gaussian_increments 0 t (le_refl 0) ht
        have hincr : Integrable (fun ω => W.toAdapted.process t ω - W.toAdapted.process 0 ω) μ :=
          hgauss.integrable
        have heq : (fun ω => W.toAdapted.process t ω - W.toAdapted.process 0 ω) =ᶠ[ae μ]
                   W.toAdapted.process t := by
          filter_upwards [W.initial] with ω h0; simp [h0]
        exact hincr.congr heq
      · push_neg at ht
        have heq : W.toAdapted.process t =ᶠ[ae μ] (fun _ => (0 : ℝ)) := by
          filter_upwards [W.nonneg_time t (le_of_lt ht)] with ω h0; exact h0
        exact (integrable_const (0 : ℝ)).congr heq.symm
    martingale_property := fun s t hst A hA => by
      by_cases hs : s ≥ 0
      · have hgauss := W.gaussian_increments s t hs hst
        have hmean : ∫ ω, (W.toAdapted.process t ω - W.toAdapted.process s ω) ∂μ = 0 :=
          hgauss.mean_eq
        have hindep := W.independent_increments s t hs hst
        have hindep_symm := hindep.symm
        let incr := fun ω => W.toAdapted.process t ω - W.toAdapted.process s ω
        have hm₂ : W.F.σ_algebra s ≤ ‹MeasurableSpace Ω› := W.F.le_ambient s
        haveI : SigmaFinite (μ.trim hm₂) := inferInstance
        have hincr_sm : StronglyMeasurable[MeasurableSpace.comap incr inferInstance] incr :=
          _root_.SPDE.Probability.stronglyMeasurable_comap_self incr
        have hm₁ : MeasurableSpace.comap incr inferInstance ≤ ‹MeasurableSpace Ω› := by
          apply MeasurableSpace.comap_le_iff_le_map.mpr
          intro s' hs'
          have hWt : Measurable (W.toAdapted.process t) :=
            (W.toAdapted.adapted t).mono (W.F.le_ambient t) le_rfl
          have hWs : Measurable (W.toAdapted.process s) :=
            (W.toAdapted.adapted s).mono (W.F.le_ambient s) le_rfl
          exact (hWt.sub hWs) hs'
        have hincr_int := hgauss.integrable
        have hzero : ∫ ω in A, incr ω ∂μ = 0 :=
          Probability.setIntegral_eq_zero_of_indep_zero_mean hm₁ hm₂ hincr_sm hincr_int hindep_symm hmean A hA
        have hWt_int : Integrable (W.toAdapted.process t) μ := by
          have h0 := W.gaussian_increments 0 t (le_refl 0) (le_trans hs hst)
          have hincr0 : Integrable (fun ω => W.toAdapted.process t ω - W.toAdapted.process 0 ω) μ := h0.integrable
          have heq : (fun ω => W.toAdapted.process t ω - W.toAdapted.process 0 ω) =ᶠ[ae μ] W.toAdapted.process t := by
            filter_upwards [W.initial] with ω h0'; simp [h0']
          exact hincr0.congr heq
        have hWs_int : Integrable (W.toAdapted.process s) μ := by
          have h0 := W.gaussian_increments 0 s (le_refl 0) hs
          have hincr0 : Integrable (fun ω => W.toAdapted.process s ω - W.toAdapted.process 0 ω) μ := h0.integrable
          have heq : (fun ω => W.toAdapted.process s ω - W.toAdapted.process 0 ω) =ᶠ[ae μ] W.toAdapted.process s := by
            filter_upwards [W.initial] with ω h0'; simp [h0']
          exact hincr0.congr heq
        have heq' : ∀ ω, W.toAdapted.process t ω = W.toAdapted.process s ω + incr ω := by
          intro ω; simp only [incr]; ring
        have hsum : ∫ ω in A, W.toAdapted.process t ω ∂μ =
                    ∫ ω in A, W.toAdapted.process s ω ∂μ + ∫ ω in A, incr ω ∂μ := by
          have hfun_eq : (fun ω => W.toAdapted.process t ω) =
                         (fun ω => W.toAdapted.process s ω + incr ω) := funext heq'
          rw [hfun_eq]
          exact integral_add hWs_int.integrableOn hincr_int.integrableOn
        rw [hsum, hzero, add_zero]
      · push_neg at hs
        have hWs_zero : ∫ ω in A, W.toAdapted.process s ω ∂μ = 0 := by
          have heq : ∫ ω in A, W.toAdapted.process s ω ∂μ =
                     ∫ ω in A, (0 : ℝ) ∂μ := by
            apply setIntegral_congr_ae (W.F.le_ambient s A hA)
            filter_upwards [W.nonneg_time s (le_of_lt hs)] with ω h0 _
            exact h0
          rw [heq]; simp
        have hWt_zero : ∫ ω in A, W.toAdapted.process t ω ∂μ = 0 := by
          by_cases ht : t ≤ 0
          · have heq : ∫ ω in A, W.toAdapted.process t ω ∂μ =
                       ∫ ω in A, (0 : ℝ) ∂μ := by
              apply setIntegral_congr_ae (W.F.le_ambient s A hA)
              filter_upwards [W.nonneg_time t ht] with ω h0 _
              exact h0
            rw [heq]; simp
          · push_neg at ht
            have ht' : 0 ≤ t := le_of_lt ht
            have hA0 : @MeasurableSet Ω (W.F.σ_algebra 0) A :=
              (W.F.mono s 0 (le_of_lt hs)) A hA
            have hWt_eq : ∫ ω in A, W.toAdapted.process t ω ∂μ =
                ∫ ω in A, (W.toAdapted.process t ω - W.toAdapted.process 0 ω) ∂μ := by
              apply setIntegral_congr_ae (W.F.le_ambient 0 A hA0)
              filter_upwards [W.initial] with ω h0 _
              simp [h0]
            rw [hWt_eq]
            set incr0 := fun ω => W.toAdapted.process t ω - W.toAdapted.process 0 ω
            have hm₂ : W.F.σ_algebra 0 ≤ ‹MeasurableSpace Ω› := W.F.le_ambient 0
            haveI : SigmaFinite (μ.trim hm₂) := inferInstance
            have hincr0_sm : StronglyMeasurable[MeasurableSpace.comap incr0 inferInstance] incr0 :=
              _root_.SPDE.Probability.stronglyMeasurable_comap_self incr0
            have hm₁ : MeasurableSpace.comap incr0 inferInstance ≤ ‹MeasurableSpace Ω› := by
              apply MeasurableSpace.comap_le_iff_le_map.mpr
              intro s' hs'
              exact (((W.toAdapted.adapted t).mono (W.F.le_ambient t) le_rfl).sub
                ((W.toAdapted.adapted 0).mono (W.F.le_ambient 0) le_rfl)) hs'
            have hincr0_int := (W.gaussian_increments 0 t (le_refl 0) ht').integrable
            have hindep0 := (W.independent_increments 0 t (le_refl 0) ht').symm
            have hmean0 := W.increment_mean_zero 0 t (le_refl 0) ht'
            exact Probability.setIntegral_eq_zero_of_indep_zero_mean
              hm₁ hm₂ hincr0_sm hincr0_int hindep0 hmean0 A hA0
        rw [hWt_zero, hWs_zero]
  }
  rfl

/-- W²_t - t is a martingale (compensator property of BM quadratic variation).

    **Proof**: W_t = W_s + ΔW. Expand W_t² = W_s² + 2·W_s·ΔW + (ΔW)².
    Cross term vanishes, variance term gives (t-s)·μ(A). -/
theorem quadratic_variation_compensator (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (A : Set Ω) (hA : @MeasurableSet Ω (W.F.σ_algebra s) A) :
    ∫ ω in A, ((W.process t ω)^2 - t) ∂μ =
    ∫ ω in A, ((W.process s ω)^2 - s) ∂μ := by
  show ∫ ω in A, ((W.toAdapted.process t ω)^2 - t) ∂μ =
       ∫ ω in A, ((W.toAdapted.process s ω)^2 - s) ∂μ
  set incr := fun ω => W.toAdapted.process t ω - W.toAdapted.process s ω with incr_def
  have hWs_meas : @Measurable Ω ℝ (W.F.σ_algebra s) _ (W.toAdapted.process s) :=
    W.toAdapted.adapted s
  have hWs_int : Integrable (W.toAdapted.process s) μ :=
    (W.gaussian_increments 0 s (le_refl 0) hs).integrable.congr
      (by filter_upwards [W.initial] with ω h0'; simp [h0'])
  have hWs_sq_int : Integrable (fun ω => (W.toAdapted.process s ω)^2) μ :=
    ((W.gaussian_increments 0 s (le_refl 0) hs).all_moments 2).congr
      (by filter_upwards [W.initial] with ω h0'; simp [h0'])
  have hincr_int : Integrable incr μ := W.increment_integrable s t hs hst
  have hincr_sq_int : Integrable (fun ω => (incr ω)^2) μ :=
    W.increment_sq_integrable s t hs hst
  have hindep := W.independent_increments s t hs hst
  have hmean : ∫ ω, incr ω ∂μ = 0 := W.increment_mean_zero s t hs hst
  have hvar : ∫ ω, (incr ω)^2 ∂μ = t - s := W.increment_variance s t hs hst
  have hprod_int : Integrable (fun ω => W.toAdapted.process s ω * incr ω) μ :=
    (hWs_sq_int.add hincr_sq_int).mono'
      (hWs_int.aestronglyMeasurable.mul hincr_int.aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        rw [abs_mul]
        nlinarith [sq_abs (W.toAdapted.process s ω), sq_abs (incr ω),
                    sq_nonneg (|W.toAdapted.process s ω| - |incr ω|),
                    abs_nonneg (W.toAdapted.process s ω), abs_nonneg (incr ω)])
  have hcross : ∫ ω in A, W.toAdapted.process s ω * incr ω ∂μ = 0 :=
    Probability.setIntegral_mul_zero_of_adapted_and_indep_zero_mean
      (W.F.le_ambient s) hWs_meas hA hWs_int.integrableOn hincr_int hindep hmean
  have hm₂ : W.F.σ_algebra s ≤ ‹MeasurableSpace Ω› := W.F.le_ambient s
  haveI : SigmaFinite (μ.trim hm₂) := inferInstance
  have hincr_meas : Measurable incr :=
    ((W.toAdapted.adapted t).mono (W.F.le_ambient t) le_rfl).sub
      ((W.toAdapted.adapted s).mono (W.F.le_ambient s) le_rfl)
  have hvar_set : ∫ ω in A, (incr ω)^2 ∂μ = (μ A).toReal * (t - s) := by
    rw [Probability.setIntegral_sq_of_indep_eq_measure_mul_integral
      (W.F.le_ambient s) hincr_meas hincr_sq_int hindep A hA, hvar]
  suffices hdiff : ∫ ω in A, ((W.toAdapted.process t ω)^2 - t) ∂μ -
                   ∫ ω in A, ((W.toAdapted.process s ω)^2 - s) ∂μ = 0 by linarith
  have hWt_sq_int : Integrable (fun ω => (W.toAdapted.process t ω)^2) μ := by
    have heq : (fun ω => (W.toAdapted.process t ω)^2) =
               (fun ω => (W.toAdapted.process s ω)^2 +
                 2 * (W.toAdapted.process s ω * incr ω) + (incr ω)^2) := by
      ext ω; simp only [incr_def]; ring
    rw [heq]
    exact (hWs_sq_int.add (hprod_int.const_mul 2)).add hincr_sq_int
  have hLHS_int : IntegrableOn (fun ω => (W.toAdapted.process t ω)^2 - t) A μ :=
    (hWt_sq_int.sub (integrable_const t)).integrableOn
  have hRHS_int : IntegrableOn (fun ω => (W.toAdapted.process s ω)^2 - s) A μ :=
    (hWs_sq_int.sub (integrable_const s)).integrableOn
  rw [← integral_sub hLHS_int hRHS_int]
  have hsimplify : ∀ ω, ((W.toAdapted.process t ω)^2 - t) -
      ((W.toAdapted.process s ω)^2 - s) =
      2 * (W.toAdapted.process s ω * incr ω) + ((incr ω)^2 - (t - s)) := by
    intro ω; simp only [incr_def]; ring
  simp_rw [hsimplify]
  have hpart1_int : IntegrableOn (fun ω => 2 * (W.toAdapted.process s ω * incr ω)) A μ :=
    (hprod_int.const_mul 2).integrableOn
  have hpart2_int : IntegrableOn (fun ω => (incr ω)^2 - (t - s)) A μ :=
    (hincr_sq_int.sub (integrable_const _)).integrableOn
  rw [integral_add hpart1_int hpart2_int]
  have hcross2 : ∫ ω in A, 2 * (W.toAdapted.process s ω * incr ω) ∂μ = 0 := by
    rw [integral_const_mul, hcross, mul_zero]
  have hvar_rem : ∫ ω in A, ((incr ω)^2 - (t - s)) ∂μ = 0 := by
    rw [integral_sub hincr_sq_int.integrableOn (integrable_const _).integrableOn,
        hvar_set, setIntegral_const, smul_eq_mul]
    simp only [Measure.real]
    ring
  rw [hcross2, hvar_rem, add_zero]

/-- Brownian motion is square-integrable at every nonnegative time. -/
theorem process_sq_integrable (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => (W.process t ω) ^ 2) μ :=
  ((W.gaussian_increments 0 t (le_refl 0) ht).all_moments 2).congr
    (by filter_upwards [W.initial] with ω h0; simp [BrownianMotion.process, h0])

/-- The textbook quadratic variation of Brownian motion on `[0, ∞)` is
the deterministic process `t ↦ t`. The returned structure includes the
continuity, monotonicity, integrability, and compensator martingale proofs. -/
def quadraticVariation (W : BrownianMotion Ω μ) [IsProbabilityMeasure μ] :
    QuadraticVariation W.F μ W.process where
  variation := fun t _ => t
  adapted := fun _ _ => measurable_const
  continuous_paths := by
    filter_upwards with ω
    exact continuous_id.continuousOn
  increasing := by
    filter_upwards with ω
    intro s _ t _ hst
    exact hst
  initial := by
    filter_upwards with ω
    rfl
  compensated_square_integrable := fun t ht =>
    (W.process_sq_integrable t ht).sub (integrable_const t)
  compensated_square_martingale := fun s t hs hst A hA =>
    W.quadratic_variation_compensator s t hs hst A hA

@[simp] theorem quadraticVariation_apply (W : BrownianMotion Ω μ)
    [IsProbabilityMeasure μ] (t : ℝ) (ω : Ω) :
    W.quadraticVariation.variation t ω = t := rfl

end BrownianMotion

end SPDE
