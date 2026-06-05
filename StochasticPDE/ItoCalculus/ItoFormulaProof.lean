/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.StochasticIntegration
import StochasticPDE.ItoCalculus.ItoFormulaInfrastructure
import StochasticPDE.ItoCalculus.ItoFormulaDecomposition
import StochasticPDE.ItoCalculus.ItoIntegralProperties
import StochasticPDE.ItoCalculus.QVConvergence
import StochasticPDE.ItoCalculus.WeightedQVBound
import StochasticPDE.ItoCalculus.RemainderIntegrability

/-!
# Itô Formula Analytic Infrastructure

## Strategy

The theorem `si_increment_L2_convergence` identifies the Itô remainder as the
`L²` limit of left-point stochastic sums. `itoRemainder_adapted` obtains
adaptedness from the same approximation. The public martingale theorem is now
the generic martingale theorem for `TextbookStochasticIntegral`, so no separate
term-by-term martingale proof lives here.

For partition 0 = t₀ < t₁ < ... < tₙ = T, construct simple process:
  H_n(s) = ∂_x f(tᵢ, X_{tᵢ}) · σ_{tᵢ}  on [tᵢ, tᵢ₊₁)

Then: stoch_int(T) - ∫ H_n dW_T = error terms → 0 in L².

Error decomposition:
- Taylor remainder: controlled by ‖f''‖_∞ · |ΔX|³
- Weighted QV: Σ f''·σ² · [(ΔW)² - Δt] → 0 (weighted_qv_L2_convergence)
- Riemann sum error: Σ g(tᵢ)Δt - ∫ g ds → 0
- Cross terms: (Δt)·(ΔW) terms are O(Δt^{3/2})

## Main results

- `siIncrementApprox`: left-point stochastic sums
- `si_increment_L2_convergence`: convergence to the Itô remainder in `L²`
- `itoRemainder_adapted`: adaptedness of the limiting remainder
-/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped NNReal

noncomputable section

namespace SPDE

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Analytic regularity used by the bounded-coefficient Itô formula proof. -/
structure ItoFormulaRegularity {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ) : Prop where
  time_differentiable : ∀ x, Differentiable ℝ (fun t => f t x)
  space_contDiff : ∀ t, ContDiff ℝ 2 (fun x => f t x)
  diffusion_bounded : ∃ M : ℝ, ∀ t ω, |X.diffusion t ω| ≤ M
  drift_bounded : ∃ M : ℝ, ∀ t ω, |X.drift t ω| ≤ M
  space_deriv_bounded : ∃ M : ℝ, ∀ t x, |deriv (fun x => f t x) x| ≤ M
  space_second_deriv_bounded :
    ∃ M : ℝ, ∀ t x, |deriv (deriv (fun x => f t x)) x| ≤ M
  time_deriv_bounded : ∃ M : ℝ, ∀ t x, |deriv (fun s => f s x) t| ≤ M
  time_deriv_continuous :
    Continuous (fun p : ℝ × ℝ => deriv (fun t => f t p.2) p.1)
  space_deriv_continuous :
    Continuous (fun p : ℝ × ℝ => deriv (fun x => f p.1 x) p.2)
  space_second_deriv_continuous :
    Continuous (fun p : ℝ × ℝ => deriv (deriv (fun x => f p.1 x)) p.2)

/-- Derivative of a C² function is continuous. -/
theorem contDiff_two_deriv_continuous {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous

/-- The uniform partition time, capped at the evaluation time. -/
private def cappedPartitionTime (T : ℝ) (n : ℕ) (i u : ℝ) : ℝ :=
  min (i * T / ((n + 1 : ℕ) : ℝ)) u

/-- min(·, c) is non-expansive: min b c - min a c ≤ b - a when a ≤ b -/
private lemma min_sub_min_le_sub {a b c : ℝ} (h : a ≤ b) :
    min b c - min a c ≤ b - a := by
  simp only [min_def]; split_ifs <;> linarith

/-- Geometry of one cell in a uniform partition capped at `u`. -/
private lemma capped_partition_cell_geometry {T u : ℝ} {N : ℕ}
    (hT : 0 < T) (hu : 0 ≤ u) (hN : 0 < N) (i : Fin N) :
    let lo := min ((i : ℝ) * T / (N : ℝ)) u
    let hi := min (((i : ℝ) + 1) * T / (N : ℝ)) u
    lo ≤ hi ∧ 0 ≤ lo ∧ hi ≤ u ∧ hi - lo ≤ T / (N : ℝ) ∧
      Set.Icc lo hi ⊆ Set.Icc 0 u := by
  dsimp only
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hi_le : (i : ℝ) * T / (N : ℝ) ≤ ((i : ℝ) + 1) * T / (N : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hT.le) hN_real.le
  have hτ_le : min ((i : ℝ) * T / (N : ℝ)) u ≤
      min (((i : ℝ) + 1) * T / (N : ℝ)) u :=
    min_le_min hi_le le_rfl
  have hτ_lo_nn : 0 ≤ min ((i : ℝ) * T / (N : ℝ)) u :=
    le_min (by positivity) hu
  have hτ_hi_le_u := min_le_right (((i : ℝ) + 1) * T / (N : ℝ)) u
  have hstep : (((i : ℝ) + 1) * T / (N : ℝ)) -
      (i : ℝ) * T / (N : ℝ) = T / (N : ℝ) := by ring
  have hwidth : min (((i : ℝ) + 1) * T / (N : ℝ)) u -
      min ((i : ℝ) * T / (N : ℝ)) u ≤ T / (N : ℝ) :=
    (min_sub_min_le_sub hi_le).trans_eq hstep
  exact ⟨hτ_le, hτ_lo_nn, hτ_hi_le_u, hwidth,
    Set.Icc_subset_Icc hτ_lo_nn hτ_hi_le_u⟩

/-- A continuous real-valued path on `[0,u]` has a positive uniform absolute bound. -/
private lemma exists_pos_abs_bound_on_Icc {g : ℝ → ℝ} {u : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 u)) :
    ∃ R : ℝ, 0 < R ∧ ∀ s ∈ Set.Icc (0 : ℝ) u, |g s| ≤ R := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hg).isBounded.subset_closedBall 0
  exact ⟨max R₀ 1, by positivity, fun s hs => by
    have := hR₀ ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (Real.norm_eq_abs _ ▸ this).trans (le_max_left _ _)⟩

/-! ## Integral infrastructure for Riemann sum convergence -/

/-- Convert a Fin sum of f(↑i) to a Finset.range sum of f(i). -/
private lemma fin_sum_eq_range_sum {n : ℕ} (f : ℕ → ℝ) :
    ∑ i : Fin n, f ↑i = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Finset.sum_range_succ]

/-- Integral splitting for capped partition: ∫₀ᵘ g = Σᵢ ∫_{τᵢ}^{τᵢ₊₁} g
    where τᵢ = min(i·T/(n+1), u).
    Uses `sum_integral_adjacent_intervals` from Mathlib with Icc↔interval conversion. -/
private lemma integral_eq_sum_capped_intervals {g : ℝ → ℝ} {n : ℕ} {T u : ℝ}
    (hg : IntegrableOn g (Set.Icc 0 u) volume)
    (hT : 0 < T) (hu : 0 ≤ u) (huT : u ≤ T) :
    ∫ s in Set.Icc 0 u, g s ∂volume =
    ∑ i : Fin (n + 1), ∫ s in Set.Icc
      (min (↑(i : ℕ) * T / ↑(n + 1)) u)
      (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), g s ∂volume := by
  -- Define τ(i) = min(i * T / (n+1), u)
  let τ : ℕ → ℝ := fun i => min (↑i * T / ↑(n + 1)) u
  -- τ is monotone
  have hτ_mono : Monotone τ := by
    intro i j hij
    apply min_le_min _ le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) < ↑(n + 1)).le
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT.le
  -- τ(0) = 0
  have hτ0 : τ 0 = 0 := by simp [τ, min_eq_left hu]
  -- τ(n+1) = u
  have hτn : τ (n + 1) = u := by
    simp only [τ]
    rw [show (↑(n + 1) : ℝ) * T / ↑(n + 1) = T from by field_simp]
    exact min_eq_right huT
  -- Icc ↔ interval integral conversion
  have hicc_eq : ∀ {a b : ℝ}, a ≤ b →
      ∫ s in Set.Icc a b, g s ∂volume = ∫ s in a..b, g s := by
    intro a b hab
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
  -- Sub-interval integrability
  have hint : ∀ k < n + 1, IntervalIntegrable g volume (τ k) (τ (k + 1)) := by
    intro k hk
    apply IntegrableOn.intervalIntegrable
    rw [Set.uIcc_of_le (hτ_mono (Nat.le_succ k))]
    exact hg.mono_set (Set.Icc_subset_Icc
      (by rw [← hτ0]; exact hτ_mono (Nat.zero_le _))
      (by rw [← hτn]; exact hτ_mono (by omega)))
  -- Main proof chain
  calc ∫ s in Set.Icc 0 u, g s ∂volume
      = ∫ s in (0 : ℝ)..u, g s := hicc_eq hu
    _ = ∫ s in (τ 0)..(τ (n + 1)), g s := by rw [hτ0, hτn]
    _ = ∑ k ∈ Finset.range (n + 1), ∫ x in (τ k)..(τ (k + 1)), g x := by
          rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    _ = ∑ i : Fin (n + 1), (fun j => ∫ x in (τ j)..(τ (j + 1)), g x) ↑i := by
          rw [← fin_sum_eq_range_sum]
    _ = ∑ i : Fin (n + 1), ∫ x in (τ ↑i)..(τ (↑i + 1)), g x := by
          congr
    _ = ∑ i : Fin (n + 1), ∫ s in Set.Icc (τ ↑i) (τ (↑i + 1)), g s ∂volume := by
          congr 1; ext ⟨i, hi⟩
          exact (hicc_eq (hτ_mono (Nat.le_succ i))).symm
    _ = ∑ i : Fin (n + 1), ∫ s in Set.Icc
          (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), g s ∂volume := by
          congr 1; ext ⟨i, hi⟩; dsimp only [τ]; push_cast; ring_nf

/-- FTC on closed interval: g(b) - g(a) = ∫ s in Icc a b, deriv g s
    for differentiable g with continuous derivative.
    Follows from `intervalIntegral.integral_eq_sub_of_hasDerivAt`
    with conversion between interval and set integral. -/
private lemma ftc_set_integral {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Continuous (deriv g)) {a b : ℝ} (hab : a ≤ b) :
    g b - g a = ∫ s in Set.Icc a b, deriv g s ∂volume := by
  symm
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hg x)
    (hg'.intervalIntegrable a b)

/-- Telescoping sum for Fin: Σᵢ (f(i+1) - f(i)) = f(n) - f(0). -/
private lemma fin_sum_telescoping (f : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, (f (↑i + 1) - f ↑i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

/-- Telescoping: Σ (τᵢ₊₁ - τᵢ) = u for capped partition.
    Proof: Σᵢ₌₀ⁿ (τᵢ₊₁ - τᵢ) = τₙ₊₁ - τ₀ = min(T,u) - min(0,u) = u - 0 = u. -/
private lemma sum_capped_partition_widths {n : ℕ} {T u : ℝ}
    (hT : 0 < T) (hu : 0 ≤ u) (huT : u ≤ T) :
    ∑ i : Fin (n + 1), (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
      min (↑(i : ℕ) * T / ↑(n + 1)) u) = u := by
  -- Define τ(i) = min(i * T / (n+1), u)
  let τ : ℕ → ℝ := fun i => min (↑i * T / ↑(n + 1)) u
  -- Rewrite summand to match τ(i+1) - τ(i)
  have hsummand : ∀ i : Fin (n + 1),
      min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u - min (↑(i : ℕ) * T / ↑(n + 1)) u =
      τ ((i : ℕ) + 1) - τ (i : ℕ) := by
    intro i; simp only [τ, Nat.cast_add, Nat.cast_one]
  simp_rw [hsummand]
  -- Apply telescoping
  rw [fin_sum_telescoping τ (n + 1)]
  -- τ(n+1) - τ(0) = u - 0 = u
  simp only [τ]
  have h0 : min (↑(0 : ℕ) * T / ↑(n + 1)) u = 0 := by
    simp [min_eq_left hu]
  have hn : min (↑(n + 1) * T / ↑(n + 1)) u = u := by
    have hpos : (↑(n + 1) : ℝ) ≠ 0 := ne_of_gt (by positivity)
    rw [show (↑(n + 1) : ℝ) * T / ↑(n + 1) = T from by field_simp]
    exact min_eq_right huT
  rw [h0, hn, sub_zero]

/-- The mesh of a uniform partition tends to zero. -/
private lemma uniform_mesh_tendsto_zero (T : ℝ) :
    Filter.Tendsto (fun n : ℕ => T / ((n : ℝ) + 1)) atTop (nhds 0) := by
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := T)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      |>.congr (fun n => by simp [mul_comm T, div_eq_mul_inv])

/-- Partition error bound: if each sub-integral is within C·Δτᵢ of the corresponding cᵢ,
    then the total error |∫g - Σcᵢ| ≤ C·u. Abstracts the common pattern in E1 and E2. -/
private lemma partition_error_bound {g : ℝ → ℝ} {n : ℕ} {T u C : ℝ}
    {c : Fin (n + 1) → ℝ}
    (hg_int : IntegrableOn g (Set.Icc 0 u) volume)
    (_hC : 0 ≤ C) (hT : 0 < T) (hu : 0 ≤ u) (huT : u ≤ T)
    (hbound : ∀ i : Fin (n + 1),
        |∫ s in Set.Icc
          (min (↑(i : ℕ) * T / ↑(n + 1)) u) (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          g s ∂volume - c i| ≤
        C * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u - min (↑(i : ℕ) * T / ↑(n + 1)) u)) :
    |∫ s in Set.Icc 0 u, g s ∂volume - ∑ i : Fin (n + 1), c i| ≤ C * u := by
  rw [integral_eq_sum_capped_intervals hg_int hT hu huT, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin (n + 1), _|
      ≤ ∑ i : Fin (n + 1), |∫ s in Set.Icc
          (min (↑(i : ℕ) * T / ↑(n + 1)) u) (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          g s ∂volume - c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1),
          C * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
            min (↑(i : ℕ) * T / ↑(n + 1)) u) :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = C * u := by
        rw [← Finset.mul_sum]
        exact congrArg (C * ·) (sum_capped_partition_widths hT hu huT)

/-- Error of replacing a bounded continuous coefficient by its left endpoint
value while leaving an integrable weight exact on each partition cell. -/
private noncomputable def weightedRiemannError
    (c a : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  (∫ s in Set.Icc 0 u, c s ω * a s ω ∂volume) -
    ∑ i : Fin (n + 1),
      c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω *
        ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          a s ω ∂volume

/-- An a.e. uniformly bounded error that tends to zero a.e. tends to zero in
`L²`; square-integrability of every term is returned for later composition. -/
private theorem ae_bounded_error_L2
    [IsProbabilityMeasure μ]
    (e : ℕ → Ω → ℝ) (C : ℝ)
    (he : ∀ n, AEStronglyMeasurable (e n) μ)
    (hbound : ∀ᵐ ω ∂μ, ∀ n, |e n ω| ≤ C)
    (htend : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => e n ω) atTop (nhds 0)) :
    (∀ n, Integrable (fun ω => (e n ω) ^ 2) μ) ∧
      Filter.Tendsto (fun n => ∫ ω, (e n ω) ^ 2 ∂μ) atTop (nhds 0) := by
  have hint : ∀ n, Integrable (fun ω => (e n ω) ^ 2) μ := by
    intro n
    exact (integrable_const (C ^ 2)).mono' ((he n).pow 2)
      (hbound.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (neg_le_of_abs_le (hω n)) (abs_le.mp (hω n)).2)
  refine ⟨hint, ?_⟩
  refine fatou_squeeze_tendsto_zero_ae
    (g := fun _ _ => C ^ 2) (G := fun _ => C ^ 2)
    (fun n ω => sq_nonneg _) (fun n ω => sq_nonneg _) ?_ ?_
    (ae_of_all _ fun _ => tendsto_const_nhds) hint
    (fun _ => integrable_const _) (integrable_const _) tendsto_const_nhds
  · filter_upwards [hbound] with ω hω
    intro n
    exact sq_le_sq' (neg_le_of_abs_le (hω n)) (abs_le.mp (hω n)).2
  · filter_upwards [htend] with ω hω
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hω.pow 2

/-- Package an a.e. bounded approximation error into target measurability and
`L²` convergence. -/
private theorem approximation_error_L2
    [IsProbabilityMeasure μ]
    (target : Ω → ℝ) (approx : ℕ → Ω → ℝ) (C : ℝ)
    (happrox : ∀ n, AEStronglyMeasurable (approx n) μ)
    (hbound : ∀ᵐ ω ∂μ, ∀ n, |target ω - approx n ω| ≤ C)
    (htend : ∀ᵐ ω ∂μ,
      Filter.Tendsto (fun n => target ω - approx n ω) atTop (nhds 0)) :
    AEStronglyMeasurable target μ ∧
      (∀ n, AEStronglyMeasurable (fun ω => target ω - approx n ω) μ) ∧
      (∀ n, Integrable (fun ω => (target ω - approx n ω) ^ 2) μ) ∧
      Filter.Tendsto
        (fun n => ∫ ω, (target ω - approx n ω) ^ 2 ∂μ) atTop (nhds 0) := by
  have htarget : AEStronglyMeasurable target μ :=
    aestronglyMeasurable_of_tendsto_ae (u := atTop) happrox
      (htend.mono fun ω hω => by
        have h := (tendsto_const_nhds (x := target ω)).sub hω
        simpa only [sub_zero] using h.congr (fun n => by ring))
  have herr : ∀ n,
      AEStronglyMeasurable (fun ω => target ω - approx n ω) μ :=
    fun n => htarget.sub (happrox n)
  exact ⟨htarget, herr, ae_bounded_error_L2 _ C herr hbound htend⟩

/-- Weighted left-endpoint Riemann errors converge to zero in `L²`.

The coefficient is bounded and pathwise continuous; the weight need only be
bounded, jointly measurable, and pathwise integrable. -/
private theorem weightedRiemannError_L2_convergence
    [IsProbabilityMeasure μ]
    (c a : ℝ → Ω → ℝ) (Cc Ca T u : ℝ)
    (hCc : 0 ≤ Cc) (hCa : 0 ≤ Ca)
    (hc_bdd : ∀ s ω, |c s ω| ≤ Cc)
    (ha_bdd : ∀ s ω, |a s ω| ≤ Ca)
    (hc_meas : ∀ s, Measurable (c s))
    (ha_joint : Measurable (Function.uncurry a))
    (hca_int : ∀ᵐ ω ∂μ,
      IntegrableOn (fun s => c s ω * a s ω) (Set.Icc 0 u) volume)
    (ha_int : ∀ ω, IntegrableOn (fun s => a s ω) (Set.Icc 0 u) volume)
    (hc_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun s => c s ω) (Set.Icc 0 u))
    (hT : 0 < T) (hu : 0 ≤ u) (huT : u ≤ T) :
    (∀ n, AEStronglyMeasurable (weightedRiemannError c a T n u) μ) ∧
      (∀ n, Integrable (fun ω => (weightedRiemannError c a T n u ω) ^ 2) μ) ∧
      Filter.Tendsto
        (fun n => ∫ ω, (weightedRiemannError c a T n u ω) ^ 2 ∂μ)
        atTop (nhds 0) := by
  have hsum_sm : ∀ n, StronglyMeasurable (fun ω =>
      ∑ i : Fin (n + 1),
        c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω *
          ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            a s ω ∂volume) := by
    intro n
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_sum
    intro i _
    exact (hc_meas _).mul
      ((ha_joint.stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Set.Icc _ _))).measurable)
  have error_bound : ∀ n (ω : Ω),
      IntegrableOn (fun s => c s ω * a s ω) (Set.Icc 0 u) volume →
      ∀ D : ℝ, 0 ≤ D →
      (∀ i : Fin (n + 1), ∀ s ∈ Set.Icc
        (min (↑(i : ℕ) * T / ↑(n + 1)) u)
        (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
        |c s ω - c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω| ≤ D) →
      |weightedRiemannError c a T n u ω| ≤ D * Ca * u := by
    intro n ω hca D hD hdiff
    apply partition_error_bound hca (mul_nonneg hD hCa) hT hu huT
    intro i
    obtain ⟨hτ_le, _, _, _, hτ_sub⟩ :=
      capped_partition_cell_geometry hT hu (by omega) i
    rw [show c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω *
          (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
            a s ω ∂volume) =
        ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω * a s ω ∂volume from
      (integral_const_mul _ _).symm]
    have hg := hca.mono_set hτ_sub
    have hh := ((ha_int ω).mono_set hτ_sub).const_mul
      (c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)
    rw [(integral_sub hg hh).symm]
    calc
      |∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          (c s ω * a s ω -
            c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω * a s ω) ∂volume|
          ≤ (D * Ca) * volume.real (Set.Icc
              (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u)) := by
            rw [← Real.norm_eq_abs]
            apply norm_setIntegral_le_of_norm_le_const
              (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
            intro s hs
            rw [show c s ω * a s ω -
                c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω * a s ω =
              (c s ω - c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
                a s ω from by ring,
              Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hdiff i s hs) (ha_bdd s ω)
              (abs_nonneg _) hD
      _ = D * Ca * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
          min (↑(i : ℕ) * T / ↑(n + 1)) u) := by
            rw [Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hτ_le)]
  have herr_bdd : ∀ᵐ ω ∂μ, ∀ n,
      |weightedRiemannError c a T n u ω| ≤ 2 * Cc * Ca * u := by
    filter_upwards [hca_int] with ω hca
    intro n
    apply error_bound n ω hca (2 * Cc) (by positivity)
    intro i s hs
    calc
      |c s ω - c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω|
          ≤ |c s ω| + |c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω| := by
            simpa only [← Real.norm_eq_abs] using
              norm_sub_le (c s ω) (c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)
      _ ≤ Cc + Cc := add_le_add (hc_bdd s ω) (hc_bdd _ ω)
      _ = 2 * Cc := by ring
  have herr_ae : ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n => weightedRiemannError c a T n u ω) atTop (nhds 0) := by
    filter_upwards [hc_cont, hca_int] with ω hcont hca
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
    set η := ε / (Ca * u + 1) with hη
    have hden : 0 < Ca * u + 1 := by positivity
    have hηpos : 0 < η := div_pos hε hden
    obtain ⟨δ, hδpos, hδ⟩ :=
      (Metric.uniformContinuousOn_iff.mp huc) η hηpos
    obtain ⟨N, hN⟩ :=
      (Metric.tendsto_atTop.mp (uniform_mesh_tendsto_zero T)) δ hδpos
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hmesh_n : T / (↑n + 1) < δ := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg hT.le (by positivity))] at this
    have hbound := error_bound n ω hca η hηpos.le (fun i s hs => by
      obtain ⟨hτ_le, hτ_lo_nn, hτ_hi_le_u, hwidth, hτ_sub⟩ :=
        capped_partition_cell_geometry hT hu (by omega) i
      apply le_of_lt
      apply hδ s (hτ_sub hs)
        (min (↑(i : ℕ) * T / ↑(n + 1)) u)
        ⟨hτ_lo_nn, hτ_le.trans hτ_hi_le_u⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      norm_num only [Nat.cast_add, Nat.cast_one]
      have hwidth' := hwidth
      norm_num only [Nat.cast_add, Nat.cast_one] at hwidth'
      have hs_upper := hs.2
      norm_num only [Nat.cast_add, Nat.cast_one] at hs_upper
      linarith [hs_upper, hwidth', hmesh_n])
    calc
      |weightedRiemannError c a T n u ω| ≤ η * Ca * u := hbound
      _ < ε := by
        rw [hη]
        have : Ca * u / (Ca * u + 1) < 1 := by
          rw [div_lt_one hden]
          linarith
        calc
          ε / (Ca * u + 1) * Ca * u =
              ε * (Ca * u / (Ca * u + 1)) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left this hε
          _ = ε := mul_one ε
  have h := approximation_error_L2
    (fun ω => ∫ s in Set.Icc 0 u, c s ω * a s ω ∂volume)
    (fun n ω => ∑ i : Fin (n + 1),
      c (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω *
        ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          a s ω ∂volume)
    (2 * Cc * Ca * u) (fun n => (hsum_sm n).aestronglyMeasurable)
    herr_bdd herr_ae
  simpa only [weightedRiemannError] using ⟨h.2.1, h.2.2⟩

/-- Error from freezing only the path variable at the right endpoint of each
partition cell while retaining the exact time dependence in the integrand. -/
private noncomputable def frozenPathRiemannError
    (b : ℝ → ℝ → ℝ) (x : ℝ → Ω → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  (∫ s in Set.Icc 0 u, b s (x s ω) ∂volume) -
    ∑ i : Fin (n + 1),
      ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
        b s (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω) ∂volume

set_option maxHeartbeats 2000000 in
/-- Right-endpoint path freezing converges in `L²` for a bounded continuous
integrand evaluated along a continuous random path. -/
private theorem frozenPathRiemannError_L2_convergence
    [IsProbabilityMeasure μ]
    (b : ℝ → ℝ → ℝ) (x : ℝ → Ω → ℝ) (Cb T u : ℝ)
    (hCb : 0 ≤ Cb) (hb_bdd : ∀ s y, |b s y| ≤ Cb)
    (hb_cont : Continuous (fun p : ℝ × ℝ => b p.1 p.2))
    (hx_meas : ∀ s, Measurable (x s))
    (hx_cont : ∀ᵐ ω ∂μ, Continuous (fun s => x s ω))
    (hT : 0 < T) (hu : 0 ≤ u) (huT : u ≤ T) :
    AEStronglyMeasurable
        (fun ω => ∫ s in Set.Icc 0 u, b s (x s ω) ∂volume) μ ∧
      (∀ n, Integrable
        (fun ω => (frozenPathRiemannError b x T n u ω) ^ 2) μ) ∧
      Filter.Tendsto
        (fun n => ∫ ω, (frozenPathRiemannError b x T n u ω) ^ 2 ∂μ)
        atTop (nhds 0) := by
  have hsum_sm : ∀ n, StronglyMeasurable (fun ω =>
      ∑ i : Fin (n + 1),
        ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          b s (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω) ∂volume) := by
    intro n
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_sum
    intro i _
    exact ((hb_cont.measurable.comp
      (measurable_fst.prodMk ((hx_meas _).comp measurable_snd))).stronglyMeasurable
        |>.integral_prod_left' (μ := volume.restrict (Set.Icc _ _))).measurable
  have error_bound : ∀ n (ω : Ω),
      Continuous (fun s => x s ω) →
      ∀ D : ℝ, 0 ≤ D →
      (∀ i : Fin (n + 1), ∀ s ∈ Set.Icc
        (min (↑(i : ℕ) * T / ↑(n + 1)) u)
        (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
        |b s (x s ω) -
          b s (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω)| ≤ D) →
      |frozenPathRiemannError b x T n u ω| ≤ D * u := by
    intro n ω hx D hD hdiff
    have hg : IntegrableOn (fun s => b s (x s ω)) (Set.Icc 0 u) volume :=
      (hb_cont.comp (continuous_id.prodMk hx)).continuousOn.integrableOn_compact
        isCompact_Icc
    apply partition_error_bound hg hD hT hu huT
    intro i
    obtain ⟨hτ_le, _, _, _, hτ_sub⟩ :=
      capped_partition_cell_geometry hT hu (by omega) i
    have hg_sub := hg.mono_set hτ_sub
    have hh_sub : IntegrableOn (fun s =>
        b s (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω))
        (Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u)) volume :=
      (hb_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        |>.integrableOn_compact isCompact_Icc
    rw [(integral_sub hg_sub hh_sub).symm]
    calc
      |∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
            (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
          (b s (x s ω) -
            b s (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω)) ∂volume|
          ≤ D * volume.real (Set.Icc
              (min (↑(i : ℕ) * T / ↑(n + 1)) u)
              (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u)) := by
            rw [← Real.norm_eq_abs]
            exact norm_setIntegral_le_of_norm_le_const
              (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
              (fun s hs => by
                rw [Real.norm_eq_abs]
                exact hdiff i s hs)
      _ = D * (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u -
          min (↑(i : ℕ) * T / ↑(n + 1)) u) := by
            rw [Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hτ_le)]
  have herr_bdd : ∀ᵐ ω ∂μ, ∀ n,
      |frozenPathRiemannError b x T n u ω| ≤ 2 * Cb * u := by
    filter_upwards [hx_cont] with ω hx
    intro n
    apply error_bound n ω hx (2 * Cb) (by positivity)
    intro i s hs
    calc
      |b s (x s ω) -
          b s (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω)|
          ≤ |b s (x s ω)| +
              |b s (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω)| := by
            simpa only [← Real.norm_eq_abs] using norm_sub_le
              (b s (x s ω))
              (b s (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω))
      _ ≤ Cb + Cb := add_le_add (hb_bdd _ _) (hb_bdd _ _)
      _ = 2 * Cb := by ring
  have herr_ae : ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n => frozenPathRiemannError b x T n u ω) atTop (nhds 0) := by
    filter_upwards [hx_cont] with ω hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hx_uc : UniformContinuousOn (fun s => x s ω) (Set.Icc 0 u) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hx.continuousOn
    obtain ⟨R, hRpos, hR⟩ := exists_pos_abs_bound_on_Icc hx.continuousOn
    let K := Set.Icc (0 : ℝ) u ×ˢ Metric.closedBall (0 : ℝ) R
    have hb_uc : UniformContinuousOn
        (fun p : ℝ × ℝ => b p.1 p.2) K :=
      (isCompact_Icc.prod (isCompact_closedBall 0 R))
        |>.uniformContinuousOn_of_continuous hb_cont.continuousOn
    set η := ε / (u + 1) with hη
    have hden : 0 < u + 1 := by linarith
    have hηpos : 0 < η := div_pos hε hden
    obtain ⟨δb, hδbpos, hδb⟩ :=
      (Metric.uniformContinuousOn_iff.mp hb_uc) η hηpos
    obtain ⟨δx, hδxpos, hδx⟩ :=
      (Metric.uniformContinuousOn_iff.mp hx_uc) δb hδbpos
    obtain ⟨N, hN⟩ :=
      (Metric.tendsto_atTop.mp (uniform_mesh_tendsto_zero T)) δx hδxpos
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hmesh_n : T / (↑n + 1) < δx := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg hT.le (by positivity))] at this
    have hbound := error_bound n ω hx η hηpos.le (fun i s hs => by
      obtain ⟨hτ_le, hτ_lo_nn, hτ_hi_le_u, hwidth, hτ_sub⟩ :=
        capped_partition_cell_geometry hT hu (by omega) i
      have hs_mem := hτ_sub hs
      have hτ_mem :
          min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u ∈ Set.Icc (0 : ℝ) u :=
        ⟨hτ_lo_nn.trans hτ_le, hτ_hi_le_u⟩
      have hdist_time : dist s
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) < δx := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
        norm_num only [Nat.cast_add, Nat.cast_one]
        have hwidth' := hwidth
        norm_num only [Nat.cast_add, Nat.cast_one] at hwidth'
        have hs_lower := hs.1
        norm_num only [Nat.cast_add, Nat.cast_one] at hs_lower
        linarith [hs_lower, hwidth', hmesh_n]
      have hdist_x : dist (x s ω)
          (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω) < δb :=
        hδx s hs_mem _ hτ_mem hdist_time
      apply le_of_lt
      apply hδb (s, x s ω)
        ⟨hs_mem, Metric.mem_closedBall.mpr (by
          rw [dist_zero_right, Real.norm_eq_abs]
          exact hR s hs_mem)⟩
        (s, x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω)
        ⟨hs_mem, Metric.mem_closedBall.mpr (by
          rw [dist_zero_right, Real.norm_eq_abs]
          exact hR _ hτ_mem)⟩
      rw [dist_prod_same_left]
      exact hdist_x)
    calc
      |frozenPathRiemannError b x T n u ω| ≤ η * u := hbound
      _ < ε := by
        rw [hη]
        calc
          ε / (u + 1) * u = ε * (u / (u + 1)) := by ring
          _ < ε * 1 := by
            apply mul_lt_mul_of_pos_left _ hε
            rw [div_lt_one hden]
            linarith
          _ = ε := mul_one ε
  have h := approximation_error_L2
    (fun ω => ∫ s in Set.Icc 0 u, b s (x s ω) ∂volume)
    (fun n ω => ∑ i : Fin (n + 1),
      ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
        b s (x (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω) ∂volume)
    (2 * Cb * u) (fun n => (hsum_sm n).aestronglyMeasurable)
    herr_bdd herr_ae
  simpa only [frozenPathRiemannError] using ⟨h.1, h.2.2⟩

/-! ## Second derivative continuity -/

/-- The second derivative of a C² function is continuous. -/
theorem contDiff_two_snd_deriv_continuous {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (deriv (deriv f)) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).2.2.continuous

/-! ## SI-increment martingale approach

Instead of approximating the Itô formula remainder via simple stochastic integrals
of the partition process f'(tᵢ)·σ(tᵢ) (which requires σ-continuity in time to
converge in L²), we directly use the stochastic integral increments
ΔSIᵢ = SI(tᵢ₊₁) - SI(tᵢ).

Define: M_n(u) = Σᵢ f'ₓ(tᵢ, X_{tᵢ}) · [SI(min(tᵢ₊₁, u)) - SI(min(tᵢ, u))]

**Martingale property**: For 0 ≤ v ≤ u and A ∈ F_v,
  ∫_A M_n(u) = ∫_A M_n(v)
follows term-by-term from SI being a martingale and f'(X_{tᵢ}) being F_{tᵢ}-adapted.

**L² convergence**: M_n(u) → itoRemainderModel(u) in L² as mesh → 0.
The error decomposes as:
- Riemann sum errors for ∂_t f and f'·μ (bounded integrands, mesh → 0)
- Weighted QV error: Σ ½f''·(ΔX)² → ∫ ½f''·σ² ds (QV convergence)
- Taylor remainders: Σ Rᵢ → 0 (proved in `taylor_remainder_L2_convergence`)

None of these require σ-continuity in time. -/

/-- The SI-increment approximation to the Itô formula remainder.
    For uniform partition 0 = t₀ < t₁ < ... < t_{n+1} = T, at time u:
    M_n(u, ω) = Σᵢ f'ₓ(tᵢ, X_{tᵢ}(ω)) · [SI(min(tᵢ₊₁, u), ω) - SI(min(tᵢ, u), ω)]
    where tᵢ = i · T / (n+1). -/
def siIncrementApprox {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin (n + 1),
    deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
      (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
    (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
     X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)

/-- The SI-increment approximation at time `u` is `F_u`-measurable. -/
theorem si_increment_adapted {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    @Measurable Ω ℝ (F.σ_algebra u) _ (siIncrementApprox X f T n u) := by
  unfold siIncrementApprox
  apply Finset.measurable_sum
  intro i _
  let ti : ℝ := ↑(i : ℕ) * T / ↑(n + 1)
  let ti1 : ℝ := (↑(i : ℕ) + 1) * T / ↑(n + 1)
  have hti_nn : 0 ≤ ti := by
    dsimp [ti]
    positivity
  have hti1_nn : 0 ≤ ti1 := by
    dsimp [ti1]
    positivity
  have hti_le_ti1 : ti ≤ ti1 := by
    dsimp [ti, ti1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (↑(i : ℕ) : ℝ) ≤ ↑(i : ℕ) + 1) hT)
      (Nat.cast_nonneg _)
  by_cases htiu : ti ≤ u
  · have hcoeff : @Measurable Ω ℝ (F.σ_algebra u) _
        (fun ω => deriv (fun x => f ti x) (X.process ti ω)) :=
      (contDiff_two_deriv_continuous (hf_x ti)).measurable.comp
        ((X.process_adapted ti).mono (F.mono ti u htiu) le_rfl)
    have hsi1 : @Measurable Ω ℝ (F.σ_algebra u) _
        (X.stoch_integral (min ti1 u)) :=
      (X.stoch_integral_adapted (min ti1 u) (le_min hti1_nn hu)).mono
        (F.mono _ u (min_le_right _ _)) le_rfl
    have hsi0 : @Measurable Ω ℝ (F.σ_algebra u) _
        (X.stoch_integral (min ti u)) :=
      (X.stoch_integral_adapted (min ti u) (le_min hti_nn hu)).mono
        (F.mono _ u (min_le_right _ _)) le_rfl
    simpa [ti, ti1] using hcoeff.mul (hsi1.sub hsi0)
  · have huti : u ≤ ti := le_of_not_ge htiu
    have huti1 : u ≤ ti1 := huti.trans hti_le_ti1
    have hzero : (fun ω =>
        deriv (fun x => f ti x) (X.process ti ω) *
          (X.stoch_integral (min ti1 u) ω -
           X.stoch_integral (min ti u) ω)) = fun _ => 0 := by
      ext ω
      rw [min_eq_right huti1, min_eq_right huti, sub_self, mul_zero]
    have hzero' : (fun ω =>
        deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
          (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
          (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
           X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)) =
        fun _ => 0 := by
      simpa [ti, ti1] using hzero
    rw [hzero']
    exact measurable_const

/-- The SI-increment approximation is integrable at each time u ≥ 0.
    Each term is bounded f'(X_{tᵢ}) (bounded by Mf') times an SI increment
    (L²-integrable hence L¹ on probability space). The finite sum is integrable. -/
theorem si_increment_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (hf_x_bdd : ∃ M : ℝ, ∀ t x, |deriv (fun x => f t x) x| ≤ M)
    (T : ℝ) (_hT : 0 ≤ T) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    Integrable (siIncrementApprox X f T n u) μ := by
  -- Each term: bounded × integrable = integrable
  -- f'(X_{t_i}) is bounded by Mf', SI increments are L¹ (from L²)
  unfold siIncrementApprox
  apply integrable_finset_sum
  intro i _
  obtain ⟨Mf', hMf'⟩ := hf_x_bdd
  -- The SI values are integrable at nonneg times
  have h_nn1 : 0 ≤ min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u :=
    le_min (by positivity) hu
  have h_nn2 : 0 ≤ min (↑(i : ℕ) * T / ↑(n + 1)) u :=
    le_min (by positivity) hu
  have hSI_int := (X.stoch_integral_integrable _ h_nn1).sub
    (X.stoch_integral_integrable _ h_nn2)
  -- f'(X_{t_i}) is bounded and measurable
  have hf'_meas : Measurable (fun ω =>
      deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω)) :=
    (contDiff_two_deriv_continuous (hf_x _)).measurable.comp
      ((X.process_adapted _).mono (F.le_ambient _) le_rfl)
  exact hSI_int.bdd_mul hf'_meas.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hMf' _ _)

/-- The squared difference (M_n(u) - itoRemainderModel(u))² is integrable.
    Follows from (a-b)² ≤ 2a²+2b², both terms being integrable. -/
theorem si_increment_diff_sq_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (hf_x_bdd : ∃ M : ℝ, ∀ t x, |deriv (fun x => f t x) x| ≤ M)
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hrem_int : Integrable (itoRemainderModel X f u) μ)
    (hrem_sq_int : Integrable (fun ω => (itoRemainderModel X f u ω)^2) μ) :
    Integrable (fun ω => (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) ^ 2) μ := by
  -- (a - b)² ≤ 2a² + 2b²
  have hM_int := si_increment_integrable X f hf_x hf_x_bdd T hT n u hu
  have hdiff_int := hM_int.sub hrem_int
  -- Need AEStronglyMeasurable for the square
  have hasm : AEStronglyMeasurable
      (fun ω => (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) ^ 2) μ :=
    (hdiff_int.aestronglyMeasurable.mul hdiff_int.aestronglyMeasurable).congr
      (ae_of_all _ fun ω => by
        show (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) *
          (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) =
          (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) ^ 2
        ring)
  -- Use MemLp 2 approach: show M_n ∈ L² and R ∈ L², then difference ∈ L²
  -- itoRemainderModel ∈ L²
  have hR_memLp : MemLp (itoRemainderModel X f u) 2 μ :=
    (memLp_two_iff_integrable_sq hrem_int.aestronglyMeasurable).mpr hrem_sq_int
  -- Suffices to show siIncrementApprox ∈ L²
  suffices hM_memLp : MemLp (siIncrementApprox X f T n u) 2 μ by
    have hdiff_memLp := hM_memLp.sub hR_memLp
    exact (memLp_two_iff_integrable_sq hdiff_memLp.1).mp hdiff_memLp
  -- siIncrementApprox = Σᵢ f'(X_{tᵢ}) · ΔSI_i, each term ∈ L²
  unfold siIncrementApprox
  apply memLp_finset_sum
  intro i _
  -- f'(X_{tᵢ}) is bounded, SI increment is L²
  obtain ⟨Mf', hMf'⟩ := hf_x_bdd
  have h_nn1 : 0 ≤ min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u :=
    le_min (by positivity) hu
  have h_nn2 : 0 ≤ min (↑(i : ℕ) * T / ↑(n + 1)) u :=
    le_min (by positivity) hu
  -- SI increment is L²
  have hSI_memLp : MemLp (fun ω =>
      X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
      X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) 2 μ :=
    ((memLp_two_iff_integrable_sq
        (X.stoch_integral_integrable _ h_nn1).aestronglyMeasurable).mpr
      (X.stoch_integral_sq_integrable _ h_nn1)).sub
    ((memLp_two_iff_integrable_sq
        (X.stoch_integral_integrable _ h_nn2).aestronglyMeasurable).mpr
      (X.stoch_integral_sq_integrable _ h_nn2))
  -- f'(X_{tᵢ}) · ΔSI ∈ L²: bounded × L² → L²
  have hf'_meas : AEStronglyMeasurable (fun ω =>
      deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω)) μ :=
    ((contDiff_two_deriv_continuous (hf_x _)).measurable.comp
      ((X.process_adapted _).mono (F.le_ambient _) le_rfl)).aestronglyMeasurable
  -- Use: if g is bounded and h ∈ L², then g·h ∈ L²
  -- Proof: ∫|g·h|² = ∫ g²·h² ≤ M²·∫|h|², hence MemLp 2
  have hprod_asm : AEStronglyMeasurable (fun ω =>
      deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
      (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)) μ :=
    hf'_meas.mul hSI_memLp.1
  rw [memLp_two_iff_integrable_sq hprod_asm]
  have hsq_eq : (fun ω => (deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
      (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω)) ^ 2) =
    (fun ω => (deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω)) ^ 2 *
      (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) := by
    ext ω; ring
  rw [hsq_eq]
  -- ΔSI² is integrable (from MemLp 2)
  have hSI_sq_int : Integrable (fun ω =>
      (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hSI_memLp.1).mp hSI_memLp
  have hf'_sq_asm : AEStronglyMeasurable (fun ω =>
      (deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
        (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω)) ^ 2) μ :=
    (hf'_meas.mul hf'_meas).congr (ae_of_all _ fun ω => by simp [Pi.mul_apply, sq])
  exact hSI_sq_int.bdd_mul (c := Mf' ^ 2)
    hf'_sq_asm
    (ae_of_all _ fun ω => by
      simp only [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMf' _ _) 2)

/-- Four-term Cauchy-Schwarz: (a+b+c-d)² ≤ 4(a²+b²+c²+d²).
    Follows from the identity (a+b+c-d)² + (a-b)² + ... = 4(a²+b²+c²+d²)
    minus the nonnegative terms. -/
private lemma four_sq_sub_bound (a b c d : ℝ) :
    (a + b + c - d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a + d),
             sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (c + d)]

/-! ### Error decomposition for L² convergence

The error siIncrementApprox(u) - itoRemainderModel(u) decomposes via the telescope
identity f(u,X_u) - f(0,X_0) = Σ [spatial + time changes], combined with Taylor
expansion of the spatial changes into:

  error = E₁ + E₂ + E₃ - E₄

where:
- E₁ = ∫₀ᵘ ∂_t f(s,X_s) ds - Σ [f(τᵢ₊₁,X(τᵢ₊₁)) - f(τᵢ,X(τᵢ₊₁))]   (time Riemann)
- E₂ = ∫₀ᵘ f'(s,X_s)μ(s) ds - Σ f'(τᵢ,X(τᵢ))·ΔDᵢ                       (drift Riemann)
- E₃ = ∫₀ᵘ ½f''(s,X_s)σ²(s) ds - Σ ½f''(τᵢ,X(τᵢ))·(ΔXᵢ)²               (QV error)
- E₄ = Σ Rᵢ  (Taylor remainders)

with τᵢ = min(tᵢ, u), ΔXᵢ = X(τᵢ₊₁) - X(τᵢ), ΔDᵢ = ∫_{τᵢ}^{τᵢ₊₁} μ ds.

Each E[Eₖ²] → 0 as mesh → 0. We bound E[error²] ≤ 4Σ E[Eₖ²] via (a+b+c+d)² ≤ 4(a²+b²+c²+d²). -/

/-- Per-summand telescope algebra: S1 + S2 + S3 + S4 + f'·ΔSI = g_{i+1} - g_i,
    given ΔSI = ΔX - ΔD (from integral form). -/
private lemma summand_telescope_algebra
    (ftu_xu ft_xu ft_xi fprime_xi dx dd dsi half_fpp_xi : ℝ)
    (h_si : dsi = dx - dd) :
    -- S1          + S2              + S3                  + S4 (= spatial Taylor remainder)           + SI
    (ftu_xu - ft_xu) + (fprime_xi * dd) + (half_fpp_xi * dx ^ 2) +
    (ft_xu - ft_xi - fprime_xi * dx - half_fpp_xi * dx ^ 2) +
    (fprime_xi * dsi) = ftu_xu - ft_xi := by
  rw [h_si]; ring

/-- When t_i ≤ u, min(t_i, u) = t_i so unclamped = clamped.
    When t_i > u, both min endpoints equal u so ΔSI = 0.
    In both cases: f'(unclamped) * ΔSI = f'(clamped) * ΔSI. -/
private lemma fprime_unclamped_clamped_si
    {t_i : ℝ} {u : ℝ} (fprime_uc fprime_c dsi : ℝ)
    (h_eq : t_i ≤ u → fprime_uc = fprime_c)
    (h_zero : u < t_i → dsi = 0) :
    fprime_uc * dsi = fprime_c * dsi := by
  by_cases h : t_i ≤ u
  · rw [h_eq h]
  · push_neg at h; rw [h_zero h, mul_zero, mul_zero]

/-- Telescope lemma for sums over Fin: ∑ᵢ (g(i+1) - g(i)) = g(n) - g(0). -/
private lemma fin_sum_sub_telescope (g : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, (g (↑i + 1) - g ↑i) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- Algebraic identity for Itô error decomposition.
    Given: integral splitting, remainder definition, and sum decomposition,
    concludes SI - Rem = (∫a - S1) + (∫b - S2) + (∫c - S3) - S4. -/
private lemma error_decomp_algebra
    (SI Rem int_abc int_a int_b int_c S1 S2 S3 S4 gu g0 : ℝ)
    (h_split : int_abc = int_a + int_b + int_c)
    (h_rem : Rem = gu - g0 - int_abc)
    (h_sum : S1 + S2 + S3 + S4 + SI = gu - g0) :
    SI - Rem = (int_a - S1) + (int_b - S2) + (int_c - S3) - S4 := by
  linarith

/-- Uniform partition points, including the right endpoint of the last cell,
    lie below the terminal time. -/
private lemma partitionPoint_le_terminal (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (i : Fin (n + 1)) :
    ((i : ℝ) + 1) * T / (n + 1 : ℝ) ≤ T := by
  have hi_nat : (i : ℕ) + 1 ≤ n + 1 := by omega
  have hi : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hi_nat
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  calc
    ((i : ℝ) + 1) * T ≤ ((n : ℝ) + 1) * T :=
      mul_le_mul_of_nonneg_right hi hT
    _ = T * (↑n + 1) := by ring

private lemma partitionPoint_left_le_terminal (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (i : Fin (n + 1)) :
    (i : ℝ) * T / (n + 1 : ℝ) ≤ T := by
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : (i : ℝ) ≤ (i : ℝ) + 1) hT)
    (by positivity : (0 : ℝ) ≤ n + 1)).trans
      (partitionPoint_le_terminal T hT n i)

private lemma cappedPartitionTime_terminal_left (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (i : Fin (n + 1)) :
    cappedPartitionTime T n i T = (i : ℝ) * T / (n + 1 : ℝ) :=
  by
    unfold cappedPartitionTime
    norm_num only [Nat.cast_add, Nat.cast_one]
    exact min_eq_left (partitionPoint_left_le_terminal T hT n i)

private lemma cappedPartitionTime_terminal_right (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (i : Fin (n + 1)) :
    cappedPartitionTime T n ((i : ℝ) + 1) T =
      ((i : ℝ) + 1) * T / (n + 1 : ℝ) :=
  by
    unfold cappedPartitionTime
    norm_num only [Nat.cast_add, Nat.cast_one]
    exact min_eq_left (partitionPoint_le_terminal T hT n i)

/-- Time Riemann error in the partition proof. -/
private noncomputable def itoTimeError {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  (∫ s in Set.Icc 0 u, deriv (fun t => f t (X.process s ω)) s ∂volume) -
    ∑ i : Fin (n + 1),
      (f (cappedPartitionTime T n ((i : ℝ) + 1) u)
          (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω) -
       f (cappedPartitionTime T n i u)
          (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω))

/-- Drift Riemann error in the partition proof. -/
private noncomputable def itoDriftError {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  (∫ s in Set.Icc 0 u,
      deriv (fun x => f s x) (X.process s ω) * X.drift s ω ∂volume) -
    ∑ i : Fin (n + 1),
      deriv (fun x => f (cappedPartitionTime T n i u) x)
          (X.process (cappedPartitionTime T n i u) ω) *
        (∫ s in Set.Icc (cappedPartitionTime T n i u)
            (cappedPartitionTime T n ((i : ℝ) + 1) u),
          X.drift s ω ∂volume)

/-- Weighted quadratic-variation error in the partition proof. -/
private noncomputable def itoQVError {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  (∫ s in Set.Icc 0 u,
      (1 / 2) * deriv (deriv (fun x => f s x)) (X.process s ω) *
        (X.diffusion s ω) ^ 2 ∂volume) -
    ∑ i : Fin (n + 1),
      (1 / 2) *
        deriv (deriv (fun x => f (cappedPartitionTime T n i u) x))
          (X.process (cappedPartitionTime T n i u) ω) *
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
          X.process (cappedPartitionTime T n i u) ω) ^ 2

/-- Summed second-order Taylor remainder in the partition proof. -/
private noncomputable def itoTaylorError {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (T : ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin (n + 1),
    (f (cappedPartitionTime T n i u)
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω) -
     f (cappedPartitionTime T n i u)
        (X.process (cappedPartitionTime T n i u) ω) -
     deriv (fun x => f (cappedPartitionTime T n i u) x)
        (X.process (cappedPartitionTime T n i u) ω) *
       (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
        X.process (cappedPartitionTime T n i u) ω) -
     (1 / 2) *
       deriv (deriv (fun x => f (cappedPartitionTime T n i u) x))
         (X.process (cappedPartitionTime T n i u) ω) *
       (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
        X.process (cappedPartitionTime T n i u) ω) ^ 2)

/-- The finite Taylor-remainder sum is measurable as a function of `ω`. -/
private lemma itoTaylorError_aesm {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (T : ℝ) (n : ℕ) (u : ℝ) :
    AEStronglyMeasurable (itoTaylorError X f T n u) μ := by
  let r : Fin (n + 1) → Ω → ℝ := fun i ω =>
    f (cappedPartitionTime T n i u)
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω) -
      f (cappedPartitionTime T n i u)
        (X.process (cappedPartitionTime T n i u) ω) -
      deriv (fun x => f (cappedPartitionTime T n i u) x)
          (X.process (cappedPartitionTime T n i u) ω) *
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
          X.process (cappedPartitionTime T n i u) ω) -
      (1 / 2) *
        deriv (deriv (fun x => f (cappedPartitionTime T n i u) x))
          (X.process (cappedPartitionTime T n i u) ω) *
        (X.process (cappedPartitionTime T n ((i : ℝ) + 1) u) ω -
          X.process (cappedPartitionTime T n i u) ω) ^ 2
  change AEStronglyMeasurable (fun ω => ∑ i, r i ω) μ
  have hr : ∀ i, AEStronglyMeasurable (r i) μ := by
    intro i
    let ti := cappedPartitionTime T n i u
    let ti1 := cappedPartitionTime T n ((i : ℝ) + 1) u
    have hXi := process_aesm X ti
    have hXi1 := process_aesm X ti1
    have hf0 := (hf_x ti).continuous.comp_aestronglyMeasurable hXi
    have hf1 := (hf_x ti).continuous.comp_aestronglyMeasurable hXi1
    have hf' := (contDiff_two_deriv_continuous (hf_x ti)).comp_aestronglyMeasurable hXi
    have hf'' :=
      (contDiff_two_snd_deriv_continuous (hf_x ti)).comp_aestronglyMeasurable hXi
    have hΔX := hXi1.sub hXi
    exact ((hf1.sub hf0).sub (hf'.mul hΔX)).sub
      ((hf''.const_mul (1 / 2)).mul (hΔX.pow 2))
  exact (Finset.aestronglyMeasurable_sum Finset.univ fun i _ => hr i).congr
    (ae_of_all _ fun ω => Finset.sum_apply ω Finset.univ _)

/-- Pathwise integrability needed by the four-term Itô error decomposition. -/
private structure ItoErrorIntegrability {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ) (u : ℝ) : Prop where
  time : ∀ᵐ ω ∂μ, IntegrableOn
    (fun s => deriv (fun t => f t (X.process s ω)) s) (Set.Icc 0 u) volume
  drift : ∀ᵐ ω ∂μ, IntegrableOn
    (fun s => deriv (fun x => f s x) (X.process s ω) * X.drift s ω)
    (Set.Icc 0 u) volume
  diffusion : ∀ᵐ ω ∂μ, IntegrableOn
    (fun s => (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω) *
      (X.diffusion s ω) ^ 2) (Set.Icc 0 u) volume

/-- Continuity and uniform coefficient bounds provide all pathwise integrability
    hypotheses used by the partition error decomposition. -/
private lemma itoErrorIntegrability_of_bounds {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hf_t_cont : Continuous (fun p : ℝ × ℝ => deriv (fun t => f t p.2) p.1))
    (hf'_cont : Continuous (fun p : ℝ × ℝ => deriv (fun x => f p.1 x) p.2))
    (hf''_cont :
      Continuous (fun p : ℝ × ℝ => deriv (deriv (fun x => f p.1 x)) p.2))
    {Mμ Mσ Mf' Mf'' : ℝ}
    (hMμ : ∀ t ω, |X.drift t ω| ≤ Mμ)
    (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    (hMf' : ∀ t x, |deriv (fun x => f t x) x| ≤ Mf')
    (hMf'' : ∀ t x, |deriv (deriv (fun x => f t x)) x| ≤ Mf'')
    (hMf'_nn : 0 ≤ Mf') (hMf''_nn : 0 ≤ Mf'') :
    ItoErrorIntegrability X f u := by
  have hIcc_finite : volume (Set.Icc (0 : ℝ) u) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [X.process_continuous] with ω hω
    exact (hf_t_cont.comp (continuous_id.prodMk hω)).continuousOn.integrableOn_compact
      isCompact_Icc
  · filter_upwards [X.process_continuous] with ω hω
    exact Integrable.mono'
      (show IntegrableOn (fun _ => Mf' * Mμ) _ _ from integrableOn_const hIcc_finite)
      ((hf'_cont.comp (continuous_id.prodMk hω)).aestronglyMeasurable.restrict.mul
        (X.drift_time_integrable ω u hu).aestronglyMeasurable)
      (ae_of_all _ fun s => le_trans (norm_mul_le _ _) (by
        simp only [Real.norm_eq_abs]
        exact mul_le_mul (hMf' s _) (hMμ s ω) (abs_nonneg _) hMf'_nn))
  · filter_upwards [X.process_continuous] with ω hω
    have h_half_f'' : Continuous (fun s =>
        (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω)) :=
      continuous_const.mul (hf''_cont.comp (continuous_id.prodMk hω))
    exact Integrable.mono'
      (show IntegrableOn (fun _ => 1 / 2 * Mf'' * Mσ ^ 2) _ _ from
        integrableOn_const hIcc_finite)
      (h_half_f''.aestronglyMeasurable.restrict.mul
        (X.diffusion_sq_time_integrable ω u hu).aestronglyMeasurable)
      (ae_of_all _ fun s => by
        have h_abs1 : |1 / 2 * deriv (deriv (fun x => f s x)) (X.process s ω)| =
            1 / 2 * |deriv (deriv (fun x => f s x)) (X.process s ω)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h_abs2 : |(X.diffusion s ω) ^ 2| = (X.diffusion s ω) ^ 2 :=
          abs_of_nonneg (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, h_abs1, h_abs2]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hMf'' s _) (by norm_num))
          (sq_le_sq' (abs_le.mp (hMσ s ω)).1 (abs_le.mp (hMσ s ω)).2)
          (sq_nonneg _)
          (mul_nonneg (by norm_num) hMf''_nn))

/-- The error identity: siIncrementApprox(u) - itoRemainderModel(u) equals
    the sum of time-Riemann + drift-Riemann + QV errors minus the Taylor remainder.

    This follows from the telescope identity
    f(u,X_u) - f(0,X_0) = Σᵢ [f(τᵢ₊₁,X(τᵢ₊₁)) - f(τᵢ,X(τᵢ))]
    split into spatial and time changes, with Taylor expansion of the spatial part.

    The bound is a.e. because the proof uses `integral_form` (X = X₀ + ∫drift + SI)
    which holds a.e. in ω. -/
private lemma ito_error_identity {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (_hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T)
    (hint : ItoErrorIntegrability X f u) :
    ∀ᵐ ω ∂μ,
      siIncrementApprox X f T n u ω - itoRemainderModel X f u ω =
        itoTimeError X f T n u ω + itoDriftError X f T n u ω +
          itoQVError X f T n u ω - itoTaylorError X f T n u ω := by
  -- Step 0: Get integral_form at all partition times (a.e.)
  -- For each partition time τᵢ = min(i·T/(n+1), u), we need X(τᵢ) = X₀ + ∫drift + SI(τᵢ)
  have h_ae : ∀ᵐ ω ∂μ, ∀ i : Fin (n + 2),
      X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω =
      X.process 0 ω +
      (∫ s in Set.Icc 0 (min (↑(i : ℕ) * T / ↑(n + 1)) u), X.drift s ω ∂volume) +
      X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω := by
    rw [ae_all_iff]; intro i
    exact X.integral_form _ (le_min (by positivity) hu)
  filter_upwards [h_ae, hint.time, hint.drift, hint.diffusion]
    with ω hω hint_t hint_d hint_σ
  -- Name the four error terms
  set E1 := itoTimeError X f T n u ω with hE1_def
  set E2 := itoDriftError X f T n u ω with hE2_def
  set E3 := itoQVError X f T n u ω with hE3_def
  set E4 := itoTaylorError X f T n u ω with hE4_def
  change siIncrementApprox X f T n u ω - itoRemainderModel X f u ω =
    E1 + E2 + E3 - E4
  -- Step 1: From integral form (hω), derive ΔSI_i = ΔX_i - (∫₀^{τ_{i+1}} - ∫₀^{τ_i}) drift
  -- where τ_i = min(i·T/(n+1), u)
  have h_delta_si : ∀ i : Fin (n + 1),
      X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
      X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω =
      (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) -
      (∫ s in Set.Icc 0 (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), X.drift s ω ∂volume -
       ∫ s in Set.Icc 0 (min (↑(i : ℕ) * T / ↑(n + 1)) u), X.drift s ω ∂volume) := by
    intro i
    have h1 := hω ⟨i.val + 1, by omega⟩
    have h0 := hω ⟨i.val, by omega⟩
    -- Normalize Nat.cast: ↑(i.val + 1) → ↑i.val + 1, ↑(n + 1) → ↑n + 1
    simp only [Nat.cast_add, Nat.cast_one] at h1 h0 ⊢
    linarith
  -- Step 2: Interval splitting: ∫₀^{τ_{i+1}} - ∫₀^{τ_i} = ∫_{τ_i}^{τ_{i+1}} drift
  have h_drift_split : ∀ i : Fin (n + 1),
      ∫ s in Set.Icc 0 (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), X.drift s ω ∂volume -
      ∫ s in Set.Icc 0 (min (↑(i : ℕ) * T / ↑(n + 1)) u), X.drift s ω ∂volume =
      ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), X.drift s ω ∂volume := by
    intro i
    have h_tau_nn : 0 ≤ min (↑(i : ℕ) * T / ↑(n + 1)) u := le_min (by positivity) hu
    have h_tau_le : min (↑(i : ℕ) * T / ↑(n + 1)) u ≤
        min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u :=
      min_le_min_right u (div_le_div_of_nonneg_right
        (by nlinarith : (↑(i : ℕ) : ℝ) * T ≤ (↑(i : ℕ) + 1) * T) (Nat.cast_nonneg _))
    linarith [setIntegral_Icc_split h_tau_nn h_tau_le
      (X.drift_time_integrable ω _ (le_min (by positivity) hu))]
  -- Step 3: Combined: ΔSI = ΔX - ΔD (drift over [τ_i, τ_{i+1}])
  have h_si_xd : ∀ i : Fin (n + 1),
      X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
      X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω =
      (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) -
      ∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u), X.drift s ω ∂volume := by
    intro i; linarith [h_delta_si i, h_drift_split i]
  -- Step 4: Integral splitting ∫(a+b+c) = ∫a + ∫b + ∫c
  have h_split : ∫ s in Set.Icc 0 u,
      (deriv (fun t => f t (X.process s ω)) s +
       deriv (fun x => f s x) (X.process s ω) * X.drift s ω +
       (1 / 2) * deriv (deriv (fun x => f s x)) (X.process s ω) *
         (X.diffusion s ω) ^ 2) ∂volume =
    (∫ s in Set.Icc 0 u, deriv (fun t => f t (X.process s ω)) s ∂volume) +
    (∫ s in Set.Icc 0 u, deriv (fun x => f s x) (X.process s ω) *
       X.drift s ω ∂volume) +
    (∫ s in Set.Icc 0 u, (1 / 2) * deriv (deriv (fun x => f s x)) (X.process s ω) *
       (X.diffusion s ω) ^ 2 ∂volume) := by
    have h12 := integral_add hint_t hint_d
    have h123 := integral_add (hint_t.add hint_d) hint_σ
    simp only [Pi.add_apply] at h12 h123
    linarith
  -- Step 5: The identity follows from error_decomp_algebra
  -- We need: h_rem (itoRemainderModel unfolds) and h_sum (combined sum telescopes)
  have h_rem : itoRemainderModel X f u ω = f u (X.process u ω) - f 0 (X.process 0 ω) -
    ∫ s in Set.Icc 0 u,
      (deriv (fun t => f t (X.process s ω)) s +
       deriv (fun x => f s x) (X.process s ω) * X.drift s ω +
       (1 / 2) * deriv (deriv (fun x => f s x)) (X.process s ω) *
         (X.diffusion s ω) ^ 2) ∂volume := rfl
  -- Prove h_ident via telescope identity + linarith
  -- Step A: Define telescope function g and prove endpoints
  let g : ℕ → ℝ := fun j => f (min (↑j * T / ↑(n + 1)) u)
    (X.process (min (↑j * T / ↑(n + 1)) u) ω)
  have hg0 : g 0 = f 0 (X.process 0 ω) := by
    show f (min (↑(0 : ℕ) * T / ↑(n + 1)) u) _ = _
    simp [zero_mul, zero_div, min_eq_left hu]
  have hgn : g (n + 1) = f u (X.process u ω) := by
    show f (min (↑(n + 1) * T / ↑(n + 1)) u) _ = _
    rw [mul_div_cancel_left₀ T (Nat.cast_ne_zero.mpr (by omega : n + 1 ≠ 0)),
        min_eq_right huT]
  -- Step B: Telescope ∑(g(i+1) - g(i)) = f(u,X_u) - f(0,X_0)
  have h_tele : ∑ i : Fin (n + 1), (g (↑i + 1) - g ↑i) =
      f u (X.process u ω) - f 0 (X.process 0 ω) := by
    rw [fin_sum_sub_telescope, hgn, hg0]
  -- Step C: Per-summand identity (unclamped→clamped + algebra = g(i+1) - g(i))
  -- After combining all 5 per-summand contributions and rewriting the unclamped f'
  -- to clamped f', summand_telescope_algebra closes each summand.
  -- We prove h_sum: the 5 sums combined = f(u,X_u) - f(0,X_0)
  -- by unfolding E4 and siIncrementApprox, combining, and telescoping.
  have h_sum : (∑ i : Fin (n + 1),
      (f (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u)
        (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω) -
       f (min (↑(i : ℕ) * T / ↑(n + 1)) u)
        (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω))) +
    (∑ i : Fin (n + 1),
      deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x)
        (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
      (∫ s in Set.Icc (min (↑(i : ℕ) * T / ↑(n + 1)) u)
          (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u),
        X.drift s ω ∂volume)) +
    (∑ i : Fin (n + 1),
      (1 : ℝ) / 2 * deriv (deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x))
        (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
      (X.process (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
       X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) ^ 2) +
    E4 + siIncrementApprox X f T n u ω =
    f u (X.process u ω) - f 0 (X.process 0 ω) := by
    -- Unfold E4 and siIncrementApprox to expose their sums
    rw [hE4_def, itoTaylorError, siIncrementApprox]
    simp only [cappedPartitionTime]
    -- Combine all 5 sums into one
    simp only [← Finset.sum_add_distrib]
    -- Per-summand identity: rewrite unclamped→clamped, then algebra
    rw [show ∑ i : Fin (n + 1), _ = ∑ i : Fin (n + 1), (g (↑i + 1) - g ↑i) from
      Finset.sum_congr rfl fun i _ => by
        -- Step i: rewrite SI from unclamped to clamped f'
        have h_fprime : deriv (fun x => f (↑(i : ℕ) * T / ↑(n + 1)) x)
            (X.process (↑(i : ℕ) * T / ↑(n + 1)) ω) *
            (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
             X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) =
          deriv (fun x => f (min (↑(i : ℕ) * T / ↑(n + 1)) u) x)
            (X.process (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) *
            (X.stoch_integral (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω -
             X.stoch_integral (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω) :=
          fprime_unclamped_clamped_si _ _ _
            (fun h => by rw [min_eq_left h])
            (fun h => by
              rw [min_eq_right (le_of_lt h),
                  show min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u = u from
                    min_eq_right (by
                      have : (↑(i : ℕ) + 1) * T / ↑(n + 1) =
                        ↑(i : ℕ) * T / ↑(n + 1) + T / ↑(n + 1) := by ring
                      linarith [div_nonneg hT.le (Nat.cast_nonneg (n + 1))]),
                  sub_self])
        rw [h_fprime, h_si_xd i]
        -- Step ii: expand f'*(dx-dd) in SI term to f'*dx - f'*dd, then linarith
        conv_lhs => arg 2; rw [mul_sub]
        -- Unfold g at the endpoints so linarith can see the atoms
        have hgi : g ↑i = f (min (↑↑i * T / ↑(n + 1)) u)
            (X.process (min (↑↑i * T / ↑(n + 1)) u) ω) := rfl
        have hgi1 : g (↑i + 1) = f (min ((↑↑i + 1) * T / ↑(n + 1)) u)
            (X.process (min ((↑↑i + 1) * T / ↑(n + 1)) u) ω) := by
          change f (min ((↑((i : ℕ) + 1) : ℝ) * T / ↑(n + 1)) u)
              (X.process (min ((↑((i : ℕ) + 1) : ℝ) * T / ↑(n + 1)) u) ω) = _
          simp only [Nat.cast_add, Nat.cast_one]
        linarith]
    exact h_tele
  -- Step D: Close h_ident via linarith
  -- E1 = ∫a - ∑S1, E2 = ∫b - ∑S2, E3 = ∫c - ∑S3 (by definition)
  -- h_rem: Rem = f_u - f_0 - ∫abc
  -- h_split: ∫abc = ∫a + ∫b + ∫c
  -- h_sum: ∑S1 + ∑S2 + ∑S3 + E4 + SI = f_u - f_0
  -- Goal: SI - Rem = E1 + E2 + E3 - E4
  simp only [itoTimeError, itoDriftError, itoQVError, cappedPartitionTime] at hE1_def hE2_def hE3_def
  linarith [hE1_def, hE2_def, hE3_def, h_rem, h_split, h_sum]

/-- Four-square consequence of the exact Itô partition error identity. -/
private lemma ito_error_decomposition {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T)
    (hint : ItoErrorIntegrability X f u) :
    ∀ᵐ ω ∂μ,
      (siIncrementApprox X f T n u ω - itoRemainderModel X f u ω) ^ 2 ≤
        4 * ((itoTimeError X f T n u ω) ^ 2 +
          (itoDriftError X f T n u ω) ^ 2 +
          (itoQVError X f T n u ω) ^ 2 +
          (itoTaylorError X f T n u ω) ^ 2) := by
  filter_upwards [ito_error_identity X f hf_x T hT n u hu huT hint] with ω hω
  rw [hω]
  exact four_sq_sub_bound _ _ _ _

/-- If f = g + h pointwise a.e., then ∫f² ≤ 2∫g² + 2∫h²
    (from the pointwise inequality (a+b)² ≤ 2a²+2b²). -/
private lemma integral_sq_le_of_eq_add
    {f g h : Ω → ℝ}
    (hfgh : ∀ ω, f ω = g ω + h ω)
    (hg_sq : Integrable (fun ω => (g ω) ^ 2) μ)
    (hh_sq : Integrable (fun ω => (h ω) ^ 2) μ) :
    ∫ ω, (f ω) ^ 2 ∂μ ≤ 2 * ∫ ω, (g ω) ^ 2 ∂μ + 2 * ∫ ω, (h ω) ^ 2 ∂μ := by
  calc ∫ ω, (f ω) ^ 2 ∂μ
      = ∫ ω, (g ω + h ω) ^ 2 ∂μ := by
        congr 1; ext ω; rw [hfgh]
    _ ≤ ∫ ω, (2 * (g ω) ^ 2 + 2 * (h ω) ^ 2) ∂μ := by
        apply integral_mono_of_nonneg
        · exact ae_of_all μ (fun ω => by positivity)
        · exact (hg_sq.const_mul 2).add (hh_sq.const_mul 2)
        · exact ae_of_all μ (fun ω => by nlinarith [sq_nonneg (g ω - h ω)])
    _ = 2 * ∫ ω, (g ω) ^ 2 ∂μ + 2 * ∫ ω, (h ω) ^ 2 ∂μ := by
        rw [integral_add (hg_sq.const_mul 2) (hh_sq.const_mul 2),
            integral_const_mul, integral_const_mul]

/-- The sum of two square-integrable errors converging to zero in `L²` has the
same properties. -/
private theorem add_L2_convergence
    (e a b : ℕ → Ω → ℝ)
    (heq : ∀ n, e n = a n + b n)
    (ha_meas : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb_meas : ∀ n, AEStronglyMeasurable (b n) μ)
    (ha_int : ∀ n, Integrable (fun ω => (a n ω) ^ 2) μ)
    (hb_int : ∀ n, Integrable (fun ω => (b n ω) ^ 2) μ)
    (ha_lim : Filter.Tendsto
      (fun n => ∫ ω, (a n ω) ^ 2 ∂μ) atTop (nhds 0))
    (hb_lim : Filter.Tendsto
      (fun n => ∫ ω, (b n ω) ^ 2 ∂μ) atTop (nhds 0)) :
    (∀ n, Integrable (fun ω => (e n ω) ^ 2) μ) ∧
      Filter.Tendsto (fun n => ∫ ω, (e n ω) ^ 2 ∂μ) atTop (nhds 0) := by
  have he_int : ∀ n, Integrable (fun ω => (e n ω) ^ 2) μ := by
    intro n
    rw [heq n]
    exact (((ha_int n).const_mul 2).add ((hb_int n).const_mul 2)).mono'
      (((ha_meas n).add (hb_meas n)).pow 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (a n ω - b n ω)])
  refine ⟨he_int, ?_⟩
  have hle : ∀ n, ∫ ω, (e n ω) ^ 2 ∂μ ≤
      2 * ∫ ω, (a n ω) ^ 2 ∂μ + 2 * ∫ ω, (b n ω) ^ 2 ∂μ :=
    fun n => integral_sq_le_of_eq_add
      (fun ω => congrFun (heq n) ω) (ha_int n) (hb_int n)
  have hlim : Filter.Tendsto (fun n =>
      2 * ∫ ω, (a n ω) ^ 2 ∂μ + 2 * ∫ ω, (b n ω) ^ 2 ∂μ)
      atTop (nhds 0) := by
    simpa only [mul_zero, zero_add] using
      (ha_lim.const_mul 2).add (hb_lim.const_mul 2)
  exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hle hlim

set_option maxHeartbeats 3200000 in
/-- The SI-increment approximation converges to the Itô formula remainder in L².
    Error decomposition: M_n(u) - itoRemainderModel(u) consists of:
    1. [∫ ∂_t f ds - Σ time_terms] (time Riemann error)
    2. [∫ f'·μ ds - Σ f'·ΔD] (drift Riemann error)
    3. [∫ ½f''σ² ds - Σ ½f''·(ΔX)²] (weighted QV error)
    4. [-Σ Rᵢ] (Taylor remainders)

    Each error is shown directly to converge to zero in `L²`; the four-square
    inequality then gives convergence of their sum. -/
theorem si_increment_L2_convergence {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaRegularity X f)
    (T : ℝ) (hT : 0 < T)
    (hrem_int : Integrable (itoRemainderModel X f T) μ)
    (hrem_sq_int : Integrable (fun ω => (itoRemainderModel X f T ω)^2) μ) :
    Filter.Tendsto
      (fun n => ∫ ω, (siIncrementApprox X f T n T ω - itoRemainderModel X f T ω)^2 ∂μ)
      atTop (nhds 0) := by
  let u := T
  have hu : 0 ≤ u := by simpa [u] using hT.le
  have huT : u ≤ T := by simp [u]
  change Filter.Tendsto
    (fun n => ∫ ω, (siIncrementApprox X f T n u ω -
      itoRemainderModel X f u ω)^2 ∂μ) atTop (nhds 0)
  have hrem_int_u : Integrable (itoRemainderModel X f u) μ := by
    simpa [u] using hrem_int
  have hrem_sq_int_u : Integrable (fun ω => (itoRemainderModel X f u ω)^2) μ := by
    simpa [u] using hrem_sq_int
  let hf_t := H.time_differentiable
  let hf_x := H.space_contDiff
  let hdiff_bdd := H.diffusion_bounded
  let hdrift_bdd := H.drift_bounded
  let hf_x_bdd := H.space_deriv_bounded
  let hf_xx_bdd := H.space_second_deriv_bounded
  let hf_t_bdd := H.time_deriv_bounded
  let hf_t_cont := H.time_deriv_continuous
  let hf'_cont := H.space_deriv_continuous
  let hf''_cont := H.space_second_deriv_continuous
  -- Extract explicit bounds
  obtain ⟨Mσ, hMσ⟩ := hdiff_bdd
  obtain ⟨Mμ, hMμ⟩ := hdrift_bdd
  obtain ⟨Mf', hMf'⟩ := hf_x_bdd
  obtain ⟨Mf'', hMf''⟩ := hf_xx_bdd
  obtain ⟨Mft, hMft⟩ := hf_t_bdd
  -- Non-negativity of bounds
  have hMf''_nn : 0 ≤ Mf'' := by linarith [abs_nonneg (deriv (deriv (fun x => f 0 x)) 0), hMf'' 0 0]
  have hMft_nn : 0 ≤ Mft := by linarith [abs_nonneg (deriv (fun s => f s 0) 0), hMft 0 0]
  have hMf'_nn : 0 ≤ Mf' := by linarith [abs_nonneg (deriv (fun x => f 0 x) 0), hMf' 0 0]
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hMμ_nn : 0 ≤ Mμ := by
    have ω₀ : Ω := Classical.arbitrary Ω
    linarith [abs_nonneg (X.drift 0 ω₀), hMμ 0 ω₀]
  have herror_int : ItoErrorIntegrability X f u :=
    itoErrorIntegrability_of_bounds X f u hu hf_t_cont hf'_cont hf''_cont
      hMμ hMσ hMf' hMf'' hMf'_nn hMf''_nn
  have h_proc_meas : ∀ t, Measurable (X.process t) :=
    fun t => (X.process_adapted t).mono (F.le_ambient t) le_rfl
  let bT : ℝ → ℝ → ℝ := fun s y => deriv (fun t => f t y) s
  have h_time := frozenPathRiemannError_L2_convergence bT X.process Mft T u
    hMft_nn hMft (by simpa only [bT] using hf_t_cont)
    h_proc_meas X.process_continuous hT hu huT
  have h_time_eq : ∀ n ω, itoTimeError X f T n u ω =
      frozenPathRiemannError bT X.process T n u ω := by
    intro n ω
    simp only [itoTimeError, frozenPathRiemannError, cappedPartitionTime, bT]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hτ_le, _, _, _, _⟩ :=
      capped_partition_cell_geometry hT hu (by omega) i
    exact ftc_set_integral
      (hf_t (X.process
        (min ((↑(i : ℕ) + 1) * T / ↑(n + 1)) u) ω))
      (hf_t_cont.comp (continuous_id.prodMk continuous_const)) hτ_le
  have h_E1_sq_int : ∀ n, Integrable
      (fun ω => (itoTimeError X f T n u ω) ^ 2) μ := by
    intro n
    simpa only [h_time_eq] using h_time.2.1 n
  have h_E1_L2 : Filter.Tendsto
      (fun n => ∫ ω, (itoTimeError X f T n u ω) ^ 2 ∂μ)
      atTop (nhds 0) := by
    simpa only [h_time_eq] using h_time.2.2
  let cD : ℝ → Ω → ℝ := fun s ω =>
    deriv (fun x => f s x) (X.process s ω)
  let aD : ℝ → Ω → ℝ := X.drift
  have hcD_cont : ∀ᵐ ω ∂μ,
      ContinuousOn (fun s => cD s ω) (Set.Icc 0 u) := by
    filter_upwards [X.process_continuous] with ω hω
    exact (hf'_cont.comp (continuous_id.prodMk hω)).continuousOn
  have hcaD_int : ∀ᵐ ω ∂μ,
      IntegrableOn (fun s => cD s ω * aD s ω) (Set.Icc 0 u) volume := by
    filter_upwards [hcD_cont] with ω hc
    simpa only [cD, aD, mul_comm] using
      (X.drift_time_integrable ω u hu).bdd_mul
        (hc.aestronglyMeasurable measurableSet_Icc)
        (ae_of_all _ fun s => by
          rw [Real.norm_eq_abs]
          exact hMf' s (X.process s ω))
  have h_drift := weightedRiemannError_L2_convergence cD aD
    Mf' Mμ T u hMf'_nn hMμ_nn
    (fun s ω => hMf' s (X.process s ω)) hMμ
    (fun s => (contDiff_two_deriv_continuous (hf_x s)).measurable.comp
      (h_proc_meas s))
    (by simpa only [aD] using X.drift_jointly_measurable)
    hcaD_int
    (fun ω => by simpa only [aD] using X.drift_time_integrable ω u hu)
    hcD_cont hT hu huT
  have h_E2_sq_int : ∀ n, Integrable
      (fun ω => (itoDriftError X f T n u ω) ^ 2) μ := by
    intro n
    simpa only [itoDriftError, weightedRiemannError, cappedPartitionTime, cD, aD]
      using h_drift.2.1 n
  have h_E2_L2 : Filter.Tendsto
      (fun n => ∫ ω, (itoDriftError X f T n u ω) ^ 2 ∂μ)
      atTop (nhds 0) := by
    simpa only [itoDriftError, weightedRiemannError, cappedPartitionTime, cD, aD]
      using h_drift.2.2
  -- E3 = A + B: a weighted Riemann error plus the weighted QV discrepancy.
  let cA : ℝ → Ω → ℝ := fun s ω =>
    (1 : ℝ) / 2 * deriv (deriv (fun x => f s x)) (X.process s ω)
  let aA : ℝ → Ω → ℝ := fun s ω => (X.diffusion s ω) ^ 2
  let A : ℕ → Ω → ℝ := fun n => weightedRiemannError cA aA T n u
  let w : (n : ℕ) → Fin (n + 1) → Ω → ℝ := fun n i ω =>
    cA (min (↑(i : ℕ) * T / ↑(n + 1)) u) ω
  let B : ℕ → Ω → ℝ := fun n =>
    weightedCappedQVDiscrepancy X T u n (w n)
  let E3 : ℕ → Ω → ℝ := fun n => itoQVError X f T n u
  have hcA_bdd : ∀ s ω, |cA s ω| ≤ Mf'' / 2 := by
    intro s ω
    simp only [cA, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hMf'' s (X.process s ω)]
  have haA_bdd : ∀ s ω, |aA s ω| ≤ Mσ ^ 2 := by
    intro s ω
    change |(X.diffusion s ω) ^ 2| ≤ Mσ ^ 2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp (hMσ s ω)).1 (abs_le.mp (hMσ s ω)).2
  have hcA_cont : ∀ᵐ ω ∂μ,
      ContinuousOn (fun s => cA s ω) (Set.Icc 0 u) := by
    filter_upwards [X.process_continuous] with ω hω
    exact (continuous_const.mul
      (hf''_cont.comp (continuous_id.prodMk hω))).continuousOn
  have hcaA_int : ∀ᵐ ω ∂μ,
      IntegrableOn (fun s => cA s ω * aA s ω) (Set.Icc 0 u) volume := by
    filter_upwards [hcA_cont] with ω hc
    simpa only [cA, aA, mul_comm] using
      (X.diffusion_sq_time_integrable ω u hu).bdd_mul
        (hc.aestronglyMeasurable measurableSet_Icc)
        (ae_of_all _ fun s => by
          rw [Real.norm_eq_abs]
          exact hcA_bdd s ω)
  have h_A := weightedRiemannError_L2_convergence cA aA
    (Mf'' / 2) (Mσ ^ 2) T u
    (div_nonneg hMf''_nn (by norm_num)) (sq_nonneg Mσ)
    hcA_bdd haA_bdd
    (fun s => measurable_const.mul
      ((contDiff_two_snd_deriv_continuous (hf_x s)).measurable.comp
        (h_proc_meas s)))
    (by simpa only [aA] using X.diffusion_jointly_measurable.pow_const 2)
    hcaA_int
    (fun ω => by
      simpa only [aA] using X.diffusion_sq_time_integrable ω u hu)
    hcA_cont hT hu huT
  have h_A_meas : ∀ n, AEStronglyMeasurable (A n) μ := by
    intro n
    simpa only [A] using h_A.1 n
  have h_A_sq_int : ∀ n, Integrable (fun ω => (A n ω) ^ 2) μ := by
    intro n
    simpa only [A] using h_A.2.1 n
  have h_A_L2 : Filter.Tendsto
      (fun n => ∫ ω, (A n ω) ^ 2 ∂μ) atTop (nhds 0) := by
    simpa only [A] using h_A.2.2
  set C_B := 3 / 4 * (Mf'' ^ 2 * 8 * Mσ ^ 4 * u +
    4 * Mf'' ^ 2 * Mμ ^ 2 * Mσ ^ 2 * u * T +
    Mf'' ^ 2 * Mμ ^ 4 * u ^ 2 * T) with hCB_def
  have h_w_meas : ∀ n i, Measurable (w n i) := by
    intro n i
    exact measurable_const.mul
      ((contDiff_two_snd_deriv_continuous (hf_x _)).measurable.comp
        (h_proc_meas _))
  have h_B_meas : ∀ n, AEStronglyMeasurable (B n) μ := by
    intro n
    simpa only [B] using
      (weightedCappedQVDiscrepancy_measurable X T u n (w n)
        (h_w_meas n)).aestronglyMeasurable
  have h_B_estimate : ∀ n,
      Integrable (fun ω => (B n ω) ^ 2) μ ∧
      ∫ ω, (B n ω) ^ 2 ∂μ ≤ C_B * T / ↑(n + 1) := by
    intro n
    have h := weighted_capped_qv_L2_estimate X hMμ hMσ T u hT hu huT n
      (w n)
      (C_w := Mf'' / 2) (div_nonneg hMf''_nn (by norm_num))
      (fun i ω => by
        simp only [w, cA]
        rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1/2 from by norm_num)]
        calc 1 / 2 * |deriv (deriv (fun x => f _ x)) (X.process _ ω)|
            ≤ 1 / 2 * Mf'' :=
              mul_le_mul_of_nonneg_left (hMf'' _ _) (by norm_num)
          _ = Mf'' / 2 := by ring)
      (fun i => measurable_const.mul
        ((contDiff_two_snd_deriv_continuous (hf_x _)).measurable.comp
          (X.process_adapted _)))
    have h_eq : 3 * ((Mf'' / 2) ^ 2 * 8 * Mσ ^ 4 * u +
        4 * (Mf'' / 2) ^ 2 * Mμ ^ 2 * Mσ ^ 2 * u * T +
        (Mf'' / 2) ^ 2 * Mμ ^ 4 * u ^ 2 * T) * T / ↑(n + 1) =
        C_B * T / ↑(n + 1) := by rw [hCB_def]; ring
    exact ⟨by simpa only [B] using h.1, by simpa only [B, h_eq] using h.2⟩
  have h_B_sq_int : ∀ n, Integrable (fun ω => (B n ω) ^ 2) μ :=
    fun n => (h_B_estimate n).1
  have h_B_L2 : Filter.Tendsto
      (fun n => ∫ ω, (B n ω) ^ 2 ∂μ) atTop (nhds 0) := by
    apply squeeze_zero
    · intro n; exact integral_nonneg fun ω => sq_nonneg _
    · exact fun n => (h_B_estimate n).2
    · rw [show (0 : ℝ) = C_B * T * 0 from by ring]
      exact (tendsto_const_nhds (x := C_B * T)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by
          rw [Nat.cast_succ]; ring)
  have h_E3_eq : ∀ n, E3 n = A n + B n := by
    intro n
    funext ω
    simp only [E3, A, B, w, itoQVError, weightedRiemannError,
      weightedCappedQVDiscrepancy, cappedPartitionTime, cA, aA, Pi.add_apply]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have h_E3 := add_L2_convergence E3 A B h_E3_eq h_A_meas h_B_meas
    h_A_sq_int h_B_sq_int h_A_L2 h_B_L2
  have h_E3_sq_int : ∀ n, Integrable
      (fun ω => (itoQVError X f T n u ω) ^ 2) μ := by
    intro n
    simpa only [E3] using h_E3.1 n
  have h_E3_L2 : Filter.Tendsto
      (fun n => ∫ ω, (itoQVError X f T n u ω) ^ 2 ∂μ)
      atTop (nhds 0) := by
    simpa only [E3] using h_E3.2
  have h_E4_L2 : Filter.Tendsto
      (fun n => ∫ ω, (itoTaylorError X f T n u ω) ^ 2 ∂μ)
      atTop (nhds 0) := by
    simpa only [itoTaylorError, uniformTaylorRemainderSum,
      uniformTaylorRemainderTerm, u,
      cappedPartitionTime_terminal_left T hT.le,
      cappedPartitionTime_terminal_right T hT.le,
      Nat.cast_add, Nat.cast_one] using
      (taylor_remainder_L2_convergence X f hf_x hMμ hMσ hMf''
        hf''_cont T hT)
  have h_E4_sq_int : ∀ n, Integrable
      (fun ω => (itoTaylorError X f T n u ω) ^ 2) μ := by
    intro n
    have herr := si_increment_diff_sq_integrable X f hf_x ⟨Mf', hMf'⟩
      T hT.le n u hu hrem_int_u hrem_sq_int_u
    have hdom : Integrable (fun ω => 4 *
        ((itoTimeError X f T n u ω) ^ 2 +
          (itoDriftError X f T n u ω) ^ 2 +
          (itoQVError X f T n u ω) ^ 2 +
          (siIncrementApprox X f T n u ω -
            itoRemainderModel X f u ω) ^ 2)) μ :=
      ((((h_E1_sq_int n).add (h_E2_sq_int n)).add
        (h_E3_sq_int n)).add herr).const_mul 4
    exact hdom.mono' ((itoTaylorError_aesm X f hf_x T n u).pow 2)
      ((ito_error_identity X f hf_x T hT n u hu huT herror_int).mono
        fun ω hid => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hrearr : itoTaylorError X f T n u ω =
              itoTimeError X f T n u ω + itoDriftError X f T n u ω +
                itoQVError X f T n u ω -
                (siIncrementApprox X f T n u ω -
                  itoRemainderModel X f u ω) := by
            linarith
          rw [hrearr]
          exact four_sq_sub_bound _ _ _ _)
  have h_le : ∀ n,
      ∫ ω, (siIncrementApprox X f T n u ω -
        itoRemainderModel X f u ω) ^ 2 ∂μ ≤
      4 * ((∫ ω, (itoTimeError X f T n u ω) ^ 2 ∂μ) +
        (∫ ω, (itoDriftError X f T n u ω) ^ 2 ∂μ) +
        (∫ ω, (itoQVError X f T n u ω) ^ 2 ∂μ) +
        ∫ ω, (itoTaylorError X f T n u ω) ^ 2 ∂μ) := by
    intro n
    have herr := si_increment_diff_sq_integrable X f hf_x ⟨Mf', hMf'⟩
      T hT.le n u hu hrem_int_u hrem_sq_int_u
    have hsum : Integrable (fun ω => 4 *
        ((itoTimeError X f T n u ω) ^ 2 +
          (itoDriftError X f T n u ω) ^ 2 +
          (itoQVError X f T n u ω) ^ 2 +
          (itoTaylorError X f T n u ω) ^ 2)) μ :=
      ((((h_E1_sq_int n).add (h_E2_sq_int n)).add
        (h_E3_sq_int n)).add (h_E4_sq_int n)).const_mul 4
    calc
      ∫ ω, (siIncrementApprox X f T n u ω -
          itoRemainderModel X f u ω) ^ 2 ∂μ
          ≤ ∫ ω, 4 * ((itoTimeError X f T n u ω) ^ 2 +
              (itoDriftError X f T n u ω) ^ 2 +
              (itoQVError X f T n u ω) ^ 2 +
              (itoTaylorError X f T n u ω) ^ 2) ∂μ :=
            integral_mono_ae herr hsum
              (ito_error_decomposition X f hf_x T hT n u hu huT herror_int)
      _ = 4 * ((∫ ω, (itoTimeError X f T n u ω) ^ 2 ∂μ) +
          (∫ ω, (itoDriftError X f T n u ω) ^ 2 ∂μ) +
          (∫ ω, (itoQVError X f T n u ω) ^ 2 ∂μ) +
          ∫ ω, (itoTaylorError X f T n u ω) ^ 2 ∂μ) := by
            let e1 : Ω → ℝ := fun ω => (itoTimeError X f T n u ω) ^ 2
            let e2 : Ω → ℝ := fun ω => (itoDriftError X f T n u ω) ^ 2
            let e3 : Ω → ℝ := fun ω => (itoQVError X f T n u ω) ^ 2
            let e4 : Ω → ℝ := fun ω => (itoTaylorError X f T n u ω) ^ 2
            have h12 : ∫ ω, e1 ω + e2 ω ∂μ =
                (∫ ω, e1 ω ∂μ) + ∫ ω, e2 ω ∂μ := by
              simpa only [Pi.add_apply] using
                integral_add (h_E1_sq_int n) (h_E2_sq_int n)
            have h123 : ∫ ω, (e1 ω + e2 ω) + e3 ω ∂μ =
                ((∫ ω, e1 ω ∂μ) + ∫ ω, e2 ω ∂μ) +
                  ∫ ω, e3 ω ∂μ := by
              calc
                _ = (∫ ω, e1 ω + e2 ω ∂μ) + ∫ ω, e3 ω ∂μ := by
                  simpa only [Pi.add_apply] using
                    integral_add ((h_E1_sq_int n).add (h_E2_sq_int n))
                      (h_E3_sq_int n)
                _ = _ := by rw [h12]
            have h1234 : ∫ ω, ((e1 ω + e2 ω) + e3 ω) + e4 ω ∂μ =
                (((∫ ω, e1 ω ∂μ) + ∫ ω, e2 ω ∂μ) +
                  ∫ ω, e3 ω ∂μ) + ∫ ω, e4 ω ∂μ := by
              calc
                _ = (∫ ω, (e1 ω + e2 ω) + e3 ω ∂μ) +
                    ∫ ω, e4 ω ∂μ := by
                  simpa only [Pi.add_apply] using
                    integral_add (((h_E1_sq_int n).add (h_E2_sq_int n)).add
                      (h_E3_sq_int n)) (h_E4_sq_int n)
                _ = _ := by rw [h123]
            rw [integral_const_mul]
            exact congrArg (4 * ·) (by simpa only [e1, e2, e3, e4] using h1234)
  have h_upper : Filter.Tendsto (fun n =>
      4 * ((∫ ω, (itoTimeError X f T n u ω) ^ 2 ∂μ) +
        (∫ ω, (itoDriftError X f T n u ω) ^ 2 ∂μ) +
        (∫ ω, (itoQVError X f T n u ω) ^ 2 ∂μ) +
        ∫ ω, (itoTaylorError X f T n u ω) ^ 2 ∂μ))
      atTop (nhds 0) := by
    simpa only [zero_add, mul_zero] using
      (((h_E1_L2.add h_E2_L2).add h_E3_L2).add h_E4_L2).const_mul 4
  exact squeeze_zero
    (fun n => integral_nonneg fun ω => sq_nonneg _) h_le h_upper

/-- The Itô remainder is adapted on nonnegative times.

It is the `L²` limit of the adapted SI-increment approximations. An
almost-everywhere convergent subsequence and completeness of the filtration
then identify the remainder as an `F_t`-measurable random variable. -/
theorem itoRemainder_adapted {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    (f : ℝ → ℝ → ℝ)
    (H : ItoFormulaRegularity X f)
    (hrem_int : ∀ t, 0 ≤ t → Integrable (itoRemainderModel X f t) μ)
    (hrem_sq_int : ∀ t, 0 ≤ t →
      Integrable (fun ω => (itoRemainderModel X f t ω)^2) μ)
    (u : ℝ) (hu : 0 ≤ u) :
    @Measurable Ω ℝ (F.σ_algebra u) _ (itoRemainderModel X f u) := by
  let hf_x := H.space_contDiff
  let hf_x_bdd := H.space_deriv_bounded
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hzero : itoRemainderModel X f 0 = fun _ => 0 := by
      funext ω
      unfold itoRemainderModel
      have hmeas_zero : volume.restrict (Set.Icc (0 : ℝ) 0) = 0 := by
        rw [Measure.restrict_eq_zero, Set.Icc_self]
        simp
      rw [hmeas_zero, integral_zero_measure]
      ring
    rw [hzero]
    exact measurable_const
  · have hL2 := si_increment_L2_convergence X f H u hu_pos
      (hrem_int u hu) (hrem_sq_int u hu)
    have hint : ∀ n, Integrable
        (fun ω => (siIncrementApprox X f u n u ω - itoRemainderModel X f u ω)^2) μ :=
      fun n => si_increment_diff_sq_integrable X f hf_x hf_x_bdd
        u hu n u hu (hrem_int u hu) (hrem_sq_int u hu)
    have happ_asm : ∀ n, AEStronglyMeasurable (siIncrementApprox X f u n u) μ :=
      fun n => ((si_increment_adapted X f hf_x u hu n u hu).mono
        (F.le_ambient u) le_rfl).aestronglyMeasurable
    obtain ⟨ms, _, hlim⟩ := L2_to_ae_subseq hL2 hint happ_asm
      (hrem_int u hu).aestronglyMeasurable
    exact Filtration.measurable_of_tendsto_ae X.usual_conditions
      (fun n => si_increment_adapted X f hf_x u hu (ms n) u hu) hlim

end SPDE
