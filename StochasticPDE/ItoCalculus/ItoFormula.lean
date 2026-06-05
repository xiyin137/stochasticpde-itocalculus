/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.ItoProcess
import StochasticPDE.ItoCalculus.ItoFormulaProof

/-!
# Itô's Formula

This is the textbook-facing statement of Itô's formula. The long approximation
argument is implemented for `ItoProcessModel`; this module exposes the result
for the canonical `ItoProcess` and keeps the conversion at one private boundary.
-/

namespace SPDE

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The bounded-coefficient assumptions used by the current Itô formula proof. -/
structure ItoFormulaHypotheses {F : Filtration Ω ℝ}
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ) : Prop where
  continuous_paths : ∀ᵐ ω ∂μ, Continuous (fun t => X.process t ω)
  usual_conditions : F.usualConditions μ
  time_differentiable : ∀ x, Differentiable ℝ (fun t => f t x)
  space_contDiff : ∀ t, ContDiff ℝ 2 (fun x => f t x)
  diffusion_bounded : ∃ C, ∀ t ω, |X.diffusion.process t ω| ≤ C
  drift_bounded : ∃ C, ∀ t ω, |X.drift.process t ω| ≤ C
  space_deriv_bounded : ∃ C, ∀ t x, |deriv (fun y => f t y) x| ≤ C
  space_second_deriv_bounded :
    ∃ C, ∀ t x, |deriv (deriv (fun y => f t y)) x| ≤ C
  time_deriv_bounded : ∃ C, ∀ t x, |deriv (fun s => f s x) t| ≤ C
  time_deriv_continuous :
    Continuous (fun p : ℝ × ℝ => deriv (fun t => f t p.2) p.1)
  space_deriv_continuous :
    Continuous (fun p : ℝ × ℝ => deriv (fun x => f p.1 x) p.2)
  space_second_deriv_continuous :
    Continuous (fun p : ℝ × ℝ => deriv (deriv (fun x => f p.1 x)) p.2)
  initial_sq_integrable : Integrable (fun ω => (X.process 0 ω)^2) μ

/-- The textbook hypotheses, viewed by the legacy analytic proof. -/
noncomputable def ItoFormulaHypotheses.toRegularity {F : Filtration Ω ℝ}
    [SFinite μ]
    {X : ItoProcess F μ} {f : ℝ → ℝ → ℝ}
    (H : ItoFormulaHypotheses X f) :
    ItoFormulaRegularity
      (X.toModel H.diffusion_bounded H.continuous_paths H.usual_conditions) f where
  time_differentiable := H.time_differentiable
  space_contDiff := H.space_contDiff
  diffusion_bounded := H.diffusion_bounded
  drift_bounded := H.drift_bounded
  space_deriv_bounded := H.space_deriv_bounded
  space_second_deriv_bounded := H.space_second_deriv_bounded
  time_deriv_bounded := H.time_deriv_bounded
  time_deriv_continuous := H.time_deriv_continuous
  space_deriv_continuous := H.space_deriv_continuous
  space_second_deriv_continuous := H.space_second_deriv_continuous

/-- The multiplier of the martingale part in Itô's formula:
`∂ₓf(t, X_t)`. -/
noncomputable def itoFormulaMultiplier {F : Filtration Ω ℝ}
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  deriv (fun x => f t x) (X.process t ω)

/-- The Itô multiplier is progressively measurable. -/
theorem itoFormulaMultiplier_progressive {F : Filtration Ω ℝ}
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    MeasureTheory.ProgMeasurable F (itoFormulaMultiplier X f) := by
  intro t
  have hx := (X.progressive t).measurable
  exact (H.space_deriv_continuous.measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk hx)).stronglyMeasurable

/-- The Wiener integrand in Itô's formula:
`∂ₓf(t, X_t) σ_t`. -/
noncomputable def itoFormulaIntegrand {F : Filtration Ω ℝ}
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    ItoIntegrand F μ where
  process := fun t ω => itoFormulaMultiplier X f t ω * X.diffusion.process t ω
  progressive :=
    (itoFormulaMultiplier_progressive X f H).mul X.diffusion.progressive
  jointly_measurable := by
    exact (H.space_deriv_continuous.measurable.comp
      (measurable_fst.prodMk X.jointly_measurable)).mul
      X.diffusion.jointly_measurable
  locally_square_integrable := by
    obtain ⟨C, hC⟩ := H.space_deriv_bounded
    intro t ht
    refine Integrable.mono'
      ((X.diffusion.locally_square_integrable t ht).const_mul (|C| ^ 2))
      ?_ ?_
    · exact ((H.space_deriv_continuous.measurable.comp
          (measurable_fst.prodMk X.jointly_measurable)).mul
        X.diffusion.jointly_measurable).pow_const 2 |>.aestronglyMeasurable
    · filter_upwards with p
      simp only [Real.norm_eq_abs, abs_pow, abs_mul]
      have hm : |itoFormulaMultiplier X f p.1 p.2| ≤ |C| :=
        (hC p.1 (X.process p.1 p.2)).trans (le_abs_self C)
      calc
        (|itoFormulaMultiplier X f p.1 p.2| * |X.diffusion.process p.1 p.2|) ^ 2
            = |itoFormulaMultiplier X f p.1 p.2| ^ 2 *
                |X.diffusion.process p.1 p.2| ^ 2 := by ring
        _ ≤ |C| ^ 2 * |X.diffusion.process p.1 p.2| ^ 2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) hm 2) (sq_nonneg _)
        _ = |C| ^ 2 * |X.diffusion.process p.1 p.2 ^ 2| := by
          rw [abs_pow]
        _ = |C| ^ 2 * X.diffusion.process p.1 p.2 ^ 2 := by
          exact congrArg (fun z : ℝ => |C| ^ 2 * z)
            (abs_of_nonneg (sq_nonneg (X.diffusion.process p.1 p.2)))

/-- The uniform left-endpoint elementary approximation of
`t ↦ ∂ₓf(t, X_t)` on `[0,T]`. It has `n+1` active intervals and one final
partition value at `T`. -/
noncomputable def itoMultiplierPartitionProcess {F : Filtration Ω ℝ}
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) (T : ℝ) (hT : 0 < T)
    (n : ℕ) : SimpleProcess F where
  n := n + 2
  times i := (i : ℕ) * T / (n + 1)
  values i := itoFormulaMultiplier X f ((i : ℕ) * T / (n + 1))
  increasing := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hden : (0 : ℝ) < n + 1 := by positivity
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by exact_mod_cast hij') hT) hden
  adapted := by
    intro i
    exact (((itoFormulaMultiplier_progressive X f H).stronglyAdapted _).mono
      (F.le_ambient _)).measurable

/-- The multiplier partition is an admissible elementary Brownian integrand. -/
theorem itoMultiplierPartitionProcess_elementary {F : Filtration Ω ℝ}
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) (T : ℝ) (hT : 0 < T)
    (n : ℕ) :
    (itoMultiplierPartitionProcess X f H T hT n).IsBrownianElementary
      X.brownian.toBrownianMotion := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simpa only [X.brownian.filtration_eq] using
      ((itoFormulaMultiplier_progressive X f H).stronglyAdapted
        ((itoMultiplierPartitionProcess X f H T hT n).times i)).measurable
  · intro i
    exact ⟨H.space_deriv_bounded.choose, fun ω =>
      H.space_deriv_bounded.choose_spec _ (X.process _ ω)⟩
  · intro i
    change 0 ≤ (i : ℕ) * T / (n + 1)
    positivity

/-- Integrating the multiplier step process against the martingale part gives
the textbook left-point stochastic Riemann sum. -/
theorem itoMultiplierPartitionProcess_integralAgainst
    {F : Filtration Ω ℝ} (X : ItoProcess F μ)
    (f : ℝ → ℝ → ℝ) (H : ItoFormulaHypotheses X f)
    (T : ℝ) (hT : 0 < T) (n : ℕ) (t : ℝ) (ω : Ω) :
    (itoMultiplierPartitionProcess X f H T hT n).integralAgainst
        X.stochasticIntegral.integrator t ω =
      leftPointStochasticSum X.stochasticIntegral.process
        (itoFormulaMultiplier X f) T n t ω := by
  unfold SimpleProcess.integralAgainst leftPointStochasticSum
  simp only [itoMultiplierPartitionProcess]
  conv_lhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  have hlast : ¬((Fin.last (n + 1) : ℕ) + 1 < n + 2) := by simp
  rw [dif_neg hlast, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show (i : ℕ) + 1 < n + 2 by omega, dite_true]

/-- The left endpoint selected by `itoMultiplierPartitionProcess` at time
`s`. Outside the covered partition intervals it is set to zero. -/
private noncomputable def itoMultiplierPartitionPoint {F : Filtration Ω ℝ}
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) (T : ℝ) (hT : 0 < T)
    (n : ℕ) (s : ℝ) : ℝ :=
  let P := itoMultiplierPartitionProcess X f H T hT n
  if h : ∃ (j : Fin P.n) (_ : (j : ℕ) + 1 < P.n),
      P.times j ≤ s ∧ s < P.times ⟨(j : ℕ) + 1, ‹_›⟩
    then P.times h.choose
    else 0

/-- Every point of `[0,T)` lies in one of the uniform partition intervals. -/
private theorem itoMultiplierPartitionProcess_covers
    {F : Filtration Ω ℝ} (X : ItoProcess F μ)
    (f : ℝ → ℝ → ℝ) (H : ItoFormulaHypotheses X f)
    (T : ℝ) (hT : 0 < T) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s < T) :
    ∃ (j : Fin (itoMultiplierPartitionProcess X f H T hT n).n)
      (_ : (j : ℕ) + 1 <
        (itoMultiplierPartitionProcess X f H T hT n).n),
      (itoMultiplierPartitionProcess X f H T hT n).times j ≤ s ∧
        s < (itoMultiplierPartitionProcess X f H T hT n).times
          ⟨(j : ℕ) + 1, ‹_›⟩ := by
  let q := Nat.floor (s * (n + 1) / T)
  have hden : (0 : ℝ) < n + 1 := by positivity
  have harg : 0 ≤ s * (n + 1) / T := by positivity
  have harg_lt : s * (n + 1) / T < (n + 1 : ℕ) := by
    have hmul : s * (n + 1 : ℝ) < T * (n + 1 : ℝ) :=
      mul_lt_mul_of_pos_right hsT hden
    rw [div_lt_iff₀ hT]
    norm_num only [Nat.cast_add, Nat.cast_one]
    nlinarith
  have hq : q < n + 1 := (Nat.floor_lt harg).2 harg_lt
  let j : Fin (n + 2) := ⟨q, by omega⟩
  have hj : (j : ℕ) + 1 < n + 2 := by
    dsimp only [j]
    omega
  refine ⟨j, ?_, ?_, ?_⟩
  · simpa only [itoMultiplierPartitionProcess] using hj
  · change (q : ℝ) * T / (n + 1) ≤ s
    have hfloor := Nat.floor_le harg
    have hmul := mul_le_mul_of_nonneg_right hfloor hT.le
    have hdiv := div_le_div_of_nonneg_right hmul hden.le
    dsimp only [q] at hdiv ⊢
    convert hdiv using 1
    all_goals field_simp
  · dsimp only [itoMultiplierPartitionProcess, j]
    push_cast
    have hfloor := Nat.lt_floor_add_one (s * (n + 1) / T)
    have hmul := mul_lt_mul_of_pos_right hfloor hT
    have hdiv := div_lt_div_of_pos_right hmul hden
    dsimp only [q] at hdiv ⊢
    convert hdiv using 1
    all_goals field_simp

/-- The selected left endpoint lies within one mesh width below `s`. -/
private theorem itoMultiplierPartitionPoint_bounds
    {F : Filtration Ω ℝ} (X : ItoProcess F μ)
    (f : ℝ → ℝ → ℝ) (H : ItoFormulaHypotheses X f)
    (T : ℝ) (hT : 0 < T) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s < T) :
    s - T / (n + 1) ≤
        itoMultiplierPartitionPoint X f H T hT n s ∧
      itoMultiplierPartitionPoint X f H T hT n s ≤ s := by
  let P := itoMultiplierPartitionProcess X f H T hT n
  have hex := itoMultiplierPartitionProcess_covers X f H T hT n hs0 hsT
  have hspec := hex.choose_spec.choose_spec
  have hstep :
      P.times ⟨(hex.choose : ℕ) + 1, hex.choose_spec.choose⟩ =
        P.times hex.choose + T / (n + 1) := by
    simp only [P, itoMultiplierPartitionProcess]
    push_cast
    ring
  rw [itoMultiplierPartitionPoint, dif_pos hex]
  constructor
  · rw [hstep] at hspec
    linarith [hspec.2]
  · exact hspec.1

/-- Uniform partition left endpoints converge to the sampled time. -/
private theorem itoMultiplierPartitionPoint_tendsto
    {F : Filtration Ω ℝ} (X : ItoProcess F μ)
    (f : ℝ → ℝ → ℝ) (H : ItoFormulaHypotheses X f)
    (T : ℝ) (hT : 0 < T) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s < T) :
    Filter.Tendsto
      (fun n => itoMultiplierPartitionPoint X f H T hT n s)
      Filter.atTop (nhds s) := by
  have hnat : Filter.Tendsto (fun n : ℕ => n + 1)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn => le_trans hn (Nat.le_add_right n 1)⟩
  have hcast : Filter.Tendsto (fun n : ℕ => (n + 1 : ℝ))
      Filter.atTop Filter.atTop :=
    by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        tendsto_natCast_atTop_atTop.comp hnat
  have hwidth : Filter.Tendsto (fun n : ℕ => T / (n + 1 : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hlower : Filter.Tendsto (fun n : ℕ => s - T / (n + 1 : ℝ))
      Filter.atTop (nhds s) := by
    simpa using tendsto_const_nhds.sub hwidth
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    (fun n => (itoMultiplierPartitionPoint_bounds
      X f H T hT n hs0 hsT).1)
    (fun n => (itoMultiplierPartitionPoint_bounds
      X f H T hT n hs0 hsT).2)

/-- On the covered interval, the step process is the multiplier evaluated at
its selected left endpoint. -/
private theorem itoMultiplierPartitionProcess_valueAtTime
    {F : Filtration Ω ℝ} (X : ItoProcess F μ)
    (f : ℝ → ℝ → ℝ) (H : ItoFormulaHypotheses X f)
    (T : ℝ) (hT : 0 < T) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s < T) (ω : Ω) :
    (itoMultiplierPartitionProcess X f H T hT n).valueAtTime s ω =
      itoFormulaMultiplier X f
        (itoMultiplierPartitionPoint X f H T hT n s) ω := by
  have hex := itoMultiplierPartitionProcess_covers X f H T hT n hs0 hsT
  rw [SimpleProcess.valueAtTime, itoMultiplierPartitionPoint,
    dif_pos hex, dif_pos hex]
  rfl

/-- Along a continuous sample path, the multiplier step processes converge
pointwise at every time in `[0,T)`. -/
private theorem itoMultiplierPartitionProcess_tendsto
    {F : Filtration Ω ℝ} (X : ItoProcess F μ)
    (f : ℝ → ℝ → ℝ) (H : ItoFormulaHypotheses X f)
    (T : ℝ) (hT : 0 < T) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s < T) {ω : Ω}
    (hω : Continuous (fun u => X.process u ω)) :
    Filter.Tendsto
      (fun n => (itoMultiplierPartitionProcess X f H T hT n).valueAtTime s ω)
      Filter.atTop (nhds (itoFormulaMultiplier X f s ω)) := by
  have hmult : Continuous (fun u => itoFormulaMultiplier X f u ω) :=
    H.space_deriv_continuous.comp (continuous_id.prodMk hω)
  exact ((hmult.tendsto s).comp
    (itoMultiplierPartitionPoint_tendsto X f H T hT hs0 hsT)).congr'
      (Filter.Eventually.of_forall fun n =>
        (itoMultiplierPartitionProcess_valueAtTime
          X f H T hT n hs0 hsT ω).symm)

/-- The multiplier step processes inherit the global derivative bound. -/
private theorem itoMultiplierPartitionProcess_valueAtTime_bound
    {F : Filtration Ω ℝ} (X : ItoProcess F μ)
    (f : ℝ → ℝ → ℝ) (H : ItoFormulaHypotheses X f)
    (T : ℝ) (hT : 0 < T) (n : ℕ) (s : ℝ) (ω : Ω) :
    |(itoMultiplierPartitionProcess X f H T hT n).valueAtTime s ω| ≤
      |H.space_deriv_bounded.choose| := by
  unfold SimpleProcess.valueAtTime
  split
  · exact (H.space_deriv_bounded.choose_spec _ _).trans
      (le_abs_self H.space_deriv_bounded.choose)
  · simp

/-- The product integrands formed from the multiplier partitions converge in
`L²([0,T]×Ω)` to `∂ₓf(t,X_t) σ_t`. -/
private theorem itoMultiplierPartitionIntegrand_L2_tendsto
    {F : Filtration Ω ℝ} [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) (T : ℝ) (hT : 0 < T) :
    Filter.Tendsto
      (fun n => ∫ ω, ∫ s in Set.Icc 0 T,
        ((itoMultiplierPartitionProcess X f H T hT n).valueAtTime s ω *
            X.diffusion.process s ω -
          (itoFormulaIntegrand X f H).process s ω) ^ 2
        ∂volume ∂μ)
      Filter.atTop (nhds 0) := by
  let C := |H.space_deriv_bounded.choose|
  let P : ℕ → SimpleProcess F :=
    fun n => itoMultiplierPartitionProcess X f H T hT n
  let err : ℕ → ℝ → Ω → ℝ := fun n s ω =>
    (P n).valueAtTime s ω * X.diffusion.process s ω -
      (itoFormulaIntegrand X f H).process s ω
  let dom : ℝ → Ω → ℝ := fun s ω =>
    4 * C ^ 2 * X.diffusion.process s ω ^ 2
  have hdom_prod : Integrable (fun p : ℝ × Ω => dom p.1 p.2)
      ((volume.restrict (Set.Icc 0 T)).prod μ) := by
    exact (X.diffusion.locally_square_integrable T hT.le).const_mul _
  have hbound : ∀ n s ω, (err n s ω) ^ 2 ≤ dom s ω := by
    intro n s ω
    have hP : |(P n).valueAtTime s ω| ≤ C := by
      exact itoMultiplierPartitionProcess_valueAtTime_bound
        X f H T hT n s ω
    have hM : |itoFormulaMultiplier X f s ω| ≤ C :=
      (H.space_deriv_bounded.choose_spec s (X.process s ω)).trans
        (le_abs_self H.space_deriv_bounded.choose)
    have hsub :
        |(P n).valueAtTime s ω - itoFormulaMultiplier X f s ω| ≤
          2 * C := by
      calc
        |(P n).valueAtTime s ω - itoFormulaMultiplier X f s ω|
            ≤ |(P n).valueAtTime s ω| +
                |itoFormulaMultiplier X f s ω| := abs_sub _ _
        _ ≤ 2 * C := by linarith
    have hsq :
        ((P n).valueAtTime s ω - itoFormulaMultiplier X f s ω) ^ 2 ≤
          (2 * C) ^ 2 :=
      (sq_le_sq).2 (by
        simpa [abs_of_nonneg (by positivity : 0 ≤ 2 * C)] using hsub)
    have herr :
        (err n s ω) ^ 2 =
          ((P n).valueAtTime s ω - itoFormulaMultiplier X f s ω) ^ 2 *
            X.diffusion.process s ω ^ 2 := by
      simp only [err, itoFormulaIntegrand]
      ring
    rw [herr]
    calc
      ((P n).valueAtTime s ω - itoFormulaMultiplier X f s ω) ^ 2 *
            X.diffusion.process s ω ^ 2
          ≤ (2 * C) ^ 2 * X.diffusion.process s ω ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = dom s ω := by simp only [dom]; ring
  have herr_prod : ∀ n, Integrable
      (fun p : ℝ × Ω => (err n p.1 p.2) ^ 2)
      ((volume.restrict (Set.Icc 0 T)).prod μ) := by
    intro n
    apply hdom_prod.mono'
    · exact (((P n).valueAtTime_jointly_measurable.mul
          X.diffusion.jointly_measurable).sub
        (itoFormulaIntegrand X f H).jointly_measurable).pow_const 2
        |>.aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound n p.1 p.2
  have hpath_tendsto : ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun n => ∫ s in Set.Icc 0 T, (err n s ω) ^ 2 ∂volume)
        Filter.atTop (nhds 0) := by
    filter_upwards [H.continuous_paths, hdom_prod.prod_left_ae] with ω hω hdomω
    have herr_meas : ∀ n, AEStronglyMeasurable
        (fun s => (err n s ω) ^ 2)
        (volume.restrict (Set.Icc 0 T)) := by
      intro n
      exact ((((P n).valueAtTime_jointly_measurable.comp
          (measurable_id.prodMk measurable_const)).mul
        (X.diffusion.jointly_measurable.comp
          (measurable_id.prodMk measurable_const))).sub
        ((itoFormulaIntegrand X f H).jointly_measurable.comp
          (measurable_id.prodMk measurable_const))).pow_const 2
        |>.aestronglyMeasurable.restrict
    have hpoint : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
        Filter.Tendsto (fun n => (err n s ω) ^ 2)
          Filter.atTop (nhds 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (volume.ae_ne T)] with s hs hsne
      have hsT : s < T := lt_of_le_of_ne hs.2 hsne
      have hP := itoMultiplierPartitionProcess_tendsto
        X f H T hT hs.1 hsT hω
      have hdiff : Filter.Tendsto
          (fun n => (P n).valueAtTime s ω -
            itoFormulaMultiplier X f s ω)
          Filter.atTop (nhds 0) := by
        have hc : Filter.Tendsto
            (fun _ : ℕ => itoFormulaMultiplier X f s ω)
            Filter.atTop (nhds (itoFormulaMultiplier X f s ω)) :=
          tendsto_const_nhds
        simpa only [P, sub_self] using hP.sub hc
      have hmul : Filter.Tendsto
          (fun n => ((P n).valueAtTime s ω -
            itoFormulaMultiplier X f s ω) * X.diffusion.process s ω)
          Filter.atTop (nhds 0) := by
        simpa using hdiff.mul_const (X.diffusion.process s ω)
      have heq : (fun n => (err n s ω) ^ 2) =
          fun n => (((P n).valueAtTime s ω -
            itoFormulaMultiplier X f s ω) * X.diffusion.process s ω) ^ 2 := by
        funext n
        simp only [err, itoFormulaIntegrand]
        ring
      rw [heq]
      simpa using hmul.pow 2
    simpa using tendsto_integral_of_dominated_convergence
      (fun s => dom s ω) herr_meas hdomω
      (fun n => by
        filter_upwards with s
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hbound n s ω)
      hpoint
  have houter_meas : ∀ n, AEStronglyMeasurable
      (fun ω => ∫ s in Set.Icc 0 T, (err n s ω) ^ 2 ∂volume) μ :=
    fun n => (herr_prod n).integral_prod_right.aestronglyMeasurable
  have hdom_outer : Integrable
      (fun ω => ∫ s in Set.Icc 0 T, dom s ω ∂volume) μ :=
    hdom_prod.integral_prod_right
  have houter_bound : ∀ n, ∀ᵐ ω ∂μ,
      ‖∫ s in Set.Icc 0 T, (err n s ω) ^ 2 ∂volume‖ ≤
        ∫ s in Set.Icc 0 T, dom s ω ∂volume := by
    intro n
    filter_upwards [(herr_prod n).prod_left_ae, hdom_prod.prod_left_ae]
      with ω herrω hdomω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s => sq_nonneg _)]
    exact integral_mono_ae herrω hdomω
      (ae_of_all _ fun s => hbound n s ω)
  simpa [P, err] using
    tendsto_integral_of_dominated_convergence
      (fun ω => ∫ s in Set.Icc 0 T, dom s ω ∂volume)
      houter_meas hdom_outer houter_bound hpath_tendsto

/-- The finite-variation integrand in Itô's formula:
`∂ₜf + ∂ₓf b + 1/2 ∂ₓₓf σ²`. -/
noncomputable def itoFormulaDrift {F : Filtration Ω ℝ}
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  deriv (fun u => f u (X.process t ω)) t +
    deriv (fun x => f t x) (X.process t ω) * X.drift.process t ω +
    (1 / 2) * deriv (deriv (fun x => f t x)) (X.process t ω) *
      (X.diffusion.process t ω)^2

/-- The stochastic remainder in Itô's formula. -/
noncomputable def itoRemainder {F : Filtration Ω ℝ}
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  f t (X.process t ω) - f 0 (X.process 0 ω) -
    ∫ s in Set.Icc 0 t, itoFormulaDrift X f s ω ∂volume

/-- The complete output of Itô's formula. -/
structure ItoFormulaResult {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) where
  stochasticIntegral : TextbookStochasticIntegral F μ X.brownian
    (itoFormulaIntegrand X f H).process
  martingale : NonnegativeMartingale F μ ℝ
  process_eq : stochasticIntegral.process = itoRemainder X f
  martingale_process : martingale.process = stochasticIntegral.process

namespace ItoFormulaResult

variable {F : Filtration Ω ℝ} [IsProbabilityMeasure μ]
  {X : ItoProcess F μ} {f : ℝ → ℝ → ℝ}
  {H : ItoFormulaHypotheses X f}

/-- The martingale term starts at zero. -/
theorem initial (R : ItoFormulaResult X f H) :
    ∀ᵐ ω ∂μ, R.martingale.process 0 ω = 0 := by
  rw [R.martingale_process, R.process_eq]
  filter_upwards with ω
  simp [itoRemainder]

/-- The textbook decomposition furnished by the result object. -/
theorem formula (R : ItoFormulaResult X f H) (t : ℝ) (_ht : 0 ≤ t) :
    ∀ᵐ ω ∂μ,
      f t (X.process t ω) = f 0 (X.process 0 ω) +
        (∫ s in Set.Icc 0 t, itoFormulaDrift X f s ω ∂volume) +
        R.stochasticIntegral.process t ω := by
  rw [R.process_eq]
  filter_upwards with ω
  unfold itoRemainder
  ring

end ItoFormulaResult

/-- The Itô remainder is integrable at every nonnegative time. -/
theorem itoFormulaRemainder_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (itoRemainder X f t) μ := by
  let Xp := X.toModel H.diffusion_bounded H.continuous_paths H.usual_conditions
  have hX0 : Integrable (X.process 0) μ :=
    integrable_of_sq_integrable
      (((X.adapted 0).measurable.mono (F.le_ambient 0) le_rfl).aestronglyMeasurable)
      H.initial_sq_integrable
  simpa [Xp, itoRemainder, itoFormulaDrift, itoRemainderModel] using
    (SPDE.itoRemainder_integrable Xp f
      H.time_differentiable H.space_contDiff
      H.space_deriv_bounded.choose_spec H.time_deriv_bounded.choose_spec
      H.space_second_deriv_bounded.choose_spec H.drift_bounded.choose_spec
      H.diffusion_bounded.choose_spec H.time_deriv_continuous
      H.space_deriv_continuous H.space_second_deriv_continuous
      hX0 t ht)

/-- The Itô remainder is square-integrable at every nonnegative time. -/
theorem itoFormulaRemainder_sq_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => (itoRemainder X f t ω)^2) μ := by
  let Xp := X.toModel H.diffusion_bounded H.continuous_paths H.usual_conditions
  simpa [Xp, itoRemainder, itoFormulaDrift, itoRemainderModel] using
    (SPDE.itoRemainder_sq_integrable Xp f
      H.time_differentiable H.space_contDiff
      H.space_deriv_bounded.choose_spec H.time_deriv_bounded.choose_spec
      H.space_second_deriv_bounded.choose_spec H.drift_bounded.choose_spec
      H.diffusion_bounded.choose_spec H.time_deriv_continuous
      H.space_deriv_continuous H.space_second_deriv_continuous
      H.initial_sq_integrable t ht)

/-- The Itô remainder is adapted. Terminal-time L² convergence is enough;
coherence of textbook stochastic integrals supplies the martingale step
separately. -/
theorem itoFormulaRemainder_adapted {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) (t : ℝ) (ht : 0 ≤ t) :
    @Measurable Ω ℝ (F.σ_algebra t) _ (itoRemainder X f t) := by
  let Xp := X.toModel H.diffusion_bounded H.continuous_paths H.usual_conditions
  let R : ItoFormulaRegularity Xp f := by
    simpa only [Xp] using H.toRegularity
  have hrem_int : ∀ u, 0 ≤ u → Integrable (itoRemainderModel Xp f u) μ := by
    intro u hu
    simpa [Xp, itoRemainder, itoFormulaDrift, itoRemainderModel] using
      itoFormulaRemainder_integrable X f H u hu
  have hrem_sq : ∀ u, 0 ≤ u →
      Integrable (fun ω => (itoRemainderModel Xp f u ω) ^ 2) μ := by
    intro u hu
    simpa [Xp, itoRemainder, itoFormulaDrift, itoRemainderModel] using
      itoFormulaRemainder_sq_integrable X f H u hu
  simpa [Xp, itoRemainder, itoFormulaDrift, itoRemainderModel] using
    itoRemainder_adapted Xp f R hrem_int hrem_sq t ht

/-- The ordinary textbook Wiener integral
`∫₀ᵗ ∂ₓf(s,X_s) σ_s dW_s`, constructed by `L²` completion. -/
noncomputable def itoFormulaWienerIntegral {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    TextbookStochasticIntegral F μ X.brownian
      (itoFormulaIntegrand X f H).process where
  process := itoRemainder X f
  approximation := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      let Z : SimpleProcess F := {
        n := 1
        times := fun _ => 0
        values := fun _ _ => 0
        increasing := by
          intro i j hij
          omega
        adapted := fun _ => measurable_const
      }
      refine {
        approximants := fun _ => Z
        adapted := ?_
        bounded := ?_
        times_nonneg := ?_
        integral_L2_tendsto := ?_
        integrand_L2_tendsto := ?_
        integral_error_integrable := ?_
        integrand_error_integrable := ?_
      }
      · intro n i
        exact measurable_const
      · intro n i
        exact ⟨0, fun ω => by simp [Z]⟩
      · intro n i
        simp [Z]
      · simp [Z, SimpleProcess.stochasticIntegral_at, itoRemainder]
      · simp [Z, SimpleProcess.valueAtTime]
      · intro n
        simp [Z, SimpleProcess.stochasticIntegral_at, itoRemainder]
      · intro n
        simp [Z, SimpleProcess.valueAtTime]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      let Xp := X.toModel H.diffusion_bounded
        H.continuous_paths H.usual_conditions
      let R : ItoFormulaRegularity Xp f := by
        simpa only [Xp] using H.toRegularity
      let P : ℕ → SimpleProcess F :=
        fun n => itoMultiplierPartitionProcess X f H t htpos n
      let K : ℕ → ℝ → Ω → ℝ := fun n s ω =>
        (P n).valueAtTime s ω * X.diffusion.process s ω
      let J : ∀ n, TextbookStochasticIntegral F μ X.brownian (K n) :=
        fun n => TextbookStochasticIntegral.ofElementaryMultiplier
          X.stochasticIntegral (P n)
          (itoMultiplierPartitionProcess_elementary X f H t htpos n)
      have hJ_process : ∀ n, (J n).process t =
          siIncrementApprox Xp f t n t := by
        intro n
        funext ω
        change (P n).integralAgainst X.stochasticIntegral.integrator t ω =
          siIncrementApprox Xp f t n t ω
        rw [show P n = itoMultiplierPartitionProcess X f H t htpos n from rfl,
          itoMultiplierPartitionProcess_integralAgainst]
        rfl
      apply TextbookStochasticIntegral.approximationOfL2Limit
        X.brownian t ht K J (itoFormulaIntegrand X f H)
        (itoRemainder X f)
      · exact ((itoFormulaRemainder_adapted X f H t ht).mono
          (F.le_ambient t) le_rfl).aestronglyMeasurable
      · exact itoFormulaRemainder_sq_integrable X f H t ht
      · intro n
        have hrem_int : Integrable (itoRemainderModel Xp f t) μ := by
          simpa [Xp, itoRemainder, itoFormulaDrift, itoRemainderModel] using
            itoFormulaRemainder_integrable X f H t ht
        have hrem_sq : Integrable
            (fun ω => (itoRemainderModel Xp f t ω)^2) μ := by
          simpa [Xp, itoRemainder, itoFormulaDrift, itoRemainderModel] using
            itoFormulaRemainder_sq_integrable X f H t ht
        simpa only [hJ_process n] using
          si_increment_diff_sq_integrable Xp f H.space_contDiff
            H.space_deriv_bounded t ht n t ht hrem_int hrem_sq
      · intro n
        obtain ⟨CP, _, hP⟩ :=
          (P n).valueAtTime_uniform_bounded
            (itoMultiplierPartitionProcess_elementary X f H t htpos n).bounded
        obtain ⟨Cσ, hσ⟩ := H.diffusion_bounded
        apply diff_sq_integrable_prod
          ((P n).valueAtTime_jointly_measurable.mul
            X.diffusion.jointly_measurable)
          (itoFormulaIntegrand X f H).jointly_measurable
          ⟨CP * |Cσ|, fun s ω => by
            rw [abs_mul]
            exact mul_le_mul (hP s ω)
              ((hσ s ω).trans (le_abs_self Cσ))
              (abs_nonneg _) (by positivity)⟩
          ((itoFormulaIntegrand X f H).locally_square_integrable t ht)
      · have hrem_int : Integrable (itoRemainderModel Xp f t) μ := by
          simpa [Xp, itoRemainder, itoFormulaDrift, itoRemainderModel] using
            itoFormulaRemainder_integrable X f H t ht
        have hrem_sq : Integrable
            (fun ω => (itoRemainderModel Xp f t ω)^2) μ := by
          simpa [Xp, itoRemainder, itoFormulaDrift, itoRemainderModel] using
            itoFormulaRemainder_sq_integrable X f H t ht
        simpa only [hJ_process] using
          si_increment_L2_convergence Xp f R
            t htpos hrem_int hrem_sq
      · simpa only [K, P] using
          itoMultiplierPartitionIntegrand_L2_tendsto X f H t htpos

/-- The martingale term in Itô's formula, obtained from the generic
martingale theorem for textbook stochastic integrals. -/
noncomputable def itoFormulaMartingale {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    NonnegativeMartingale F μ ℝ where
  process := itoRemainder X f
  adapted := itoFormulaRemainder_adapted X f H
  integrable := itoFormulaRemainder_integrable X f H
  martingale_property := by
    intro s t hs _ht hst A hA
    exact (itoFormulaWienerIntegral X f H).martingale_setIntegral
      (itoFormulaRemainder_integrable X f H)
      (itoFormulaRemainder_sq_integrable X f H)
      hs hst hA

@[simp] theorem itoFormulaMartingale_process {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    (itoFormulaMartingale X f H).process = itoRemainder X f := rfl

/-- The explicit stochastic-integral term in Itô's formula:
`∫₀ᵗ ∂ₓf(s,X_s) d(∫₀ˢ σ_r dW_r) = ∫₀ᵗ ∂ₓf(s,X_s)σ_s dW_s`. -/
noncomputable def itoFormulaStochasticIntegral {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    TextbookStochasticIntegral F μ X.brownian
      (itoFormulaIntegrand X f H).process :=
  itoFormulaWienerIntegral X f H

@[simp] theorem itoFormulaStochasticIntegral_process {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    (itoFormulaStochasticIntegral X f H).process = itoRemainder X f := rfl

@[simp] theorem itoFormulaStochasticIntegral_wienerIntegrand_process
    {F : Filtration Ω ℝ} [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    (itoFormulaIntegrand X f H).process =
      fun t ω => itoFormulaMultiplier X f t ω * X.diffusion.process t ω := rfl

/-- The packaged result of Itô's formula for a textbook `ItoProcess`. -/
noncomputable def itoFormula {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    ItoFormulaResult X f H :=
  {
    stochasticIntegral := itoFormulaStochasticIntegral X f H
    martingale := itoFormulaMartingale X f H
    process_eq := itoFormulaStochasticIntegral_process X f H
    martingale_process := by
      rw [itoFormulaMartingale_process, itoFormulaStochasticIntegral_process]
  }

/-- Itô's formula for a textbook `ItoProcess`.

The final term is the constructed stochastic integral
`∫₀ᵗ ∂ₓf(s,X_s)σ_s dW_s`, represented by
`itoFormulaStochasticIntegral`. -/
theorem ito_formula {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcess F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaHypotheses X f) :
    ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ,
      f t (X.process t ω) = f 0 (X.process 0 ω) +
        (∫ s in Set.Icc 0 t, itoFormulaDrift X f s ω ∂volume) +
        (itoFormulaStochasticIntegral X f H).process t ω :=
  (itoFormula X f H).formula

end SPDE
