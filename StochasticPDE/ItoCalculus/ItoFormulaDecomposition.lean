/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.QVConvergence
import Mathlib.Analysis.Calculus.Taylor

/-!
# Itô Formula Decomposition Infrastructure

Sub-lemmas for the Itô formula L² convergence proof.

## Key results

* `ito_process_increment_L4_estimate`: fourth-moment control for process increments
* `uniformTaylorRemainderSum_sq_le`: domination of Taylor errors by discrete QV
* `taylor_remainder_L2_convergence`: convergence of the Taylor remainder sum
-/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped NNReal

noncomputable section

namespace SPDE

variable {Ω : Type*} [instΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The fourth moment of the stochastic integral increment is integrable. -/
theorem stoch_integral_increment_L4_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    {Mσ : ℝ} (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω => (X.stoch_integral t ω - X.stoch_integral s ω)^4) μ :=
  stoch_integral_increment_L4_integrable_proof X hMσ s t hs hst

/-- E[(SI(t) - SI(s))⁴] ≤ 3 Mσ⁴ (t - s)² for bounded diffusion.
    This is a consequence of the BDG inequality / quartic moment bound for
    stochastic integrals of bounded integrands. -/
theorem stoch_integral_increment_L4_bound {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    {Mσ : ℝ} (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ ω, (X.stoch_integral t ω - X.stoch_integral s ω)^4 ∂μ ≤
    3 * Mσ^4 * (t - s)^2 :=
  stoch_integral_increment_L4_bound_proof X hMσ s t hs hst

/-- Fourth-moment integrability and a quantitative estimate for bounded-coefficient
Itô-process increments. -/
theorem ito_process_increment_L4_estimate {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    {Mμ : ℝ} (hMμ : ∀ t ω, |X.drift t ω| ≤ Mμ)
    {Mσ : ℝ} (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω => (X.process t ω - X.process s ω)^4) μ ∧
      ∫ ω, (X.process t ω - X.process s ω)^4 ∂μ ≤
        8 * (Mμ^4 * (t - s)^4 + 3 * Mσ^4 * (t - s)^2) := by
  -- Drift/stochastic decomposition of the increment.
  set D : Ω → ℝ := fun ω =>
    ∫ u in Set.Icc s t, X.drift u ω ∂volume with hD_def
  set S : Ω → ℝ := fun ω => X.stoch_integral t ω - X.stoch_integral s ω with hS_def
  -- Step 1: X(t) - X(s) = D + S a.e.
  have hdecomp : ∀ᵐ ω ∂μ, X.process t ω - X.process s ω = D ω + S ω := by
    filter_upwards [X.integral_form t (le_trans hs hst), X.integral_form s hs] with ω hωt hωs
    have hsplit := setIntegral_Icc_split' hs hst
      (X.drift_time_integrable ω t (le_trans hs hst))
    simp only [D, S]; linarith
  -- Step 2: Drift bound |D(ω)| ≤ Mμ·(t-s), hence D⁴ ≤ Mμ⁴·(t-s)⁴
  have hD_bdd : ∀ ω, |D ω| ≤ Mμ * (t - s) :=
    fun ω => drift_increment_bound X hMμ s t hst ω
  have hD_fourth_bdd : ∀ ω, D ω ^ 4 ≤ Mμ ^ 4 * (t - s) ^ 4 := fun ω => by
    calc D ω ^ 4 = |D ω| ^ 4 := by
          rw [← abs_pow, abs_of_nonneg (by positivity)]
      _ ≤ (Mμ * (t - s)) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (hD_bdd ω) 4
      _ = Mμ ^ 4 * (t - s) ^ 4 := by ring
  -- Step 3: D is AEStronglyMeasurable
  have hD_asm : AEStronglyMeasurable D μ := by
    have hXt : AEStronglyMeasurable (X.process t) μ :=
      ((X.process_adapted t).mono (F.le_ambient t) le_rfl).aestronglyMeasurable
    have hXs : AEStronglyMeasurable (X.process s) μ :=
      ((X.process_adapted s).mono (F.le_ambient s) le_rfl).aestronglyMeasurable
    have hSt : AEStronglyMeasurable (X.stoch_integral t) μ :=
      X.stoch_integral_aestronglyMeasurable t (le_trans hs hst)
    have hSs : AEStronglyMeasurable (X.stoch_integral s) μ :=
      X.stoch_integral_aestronglyMeasurable s hs
    exact ((hXt.sub hXs).sub (hSt.sub hSs)).congr
      (hdecomp.mono fun ω hω => by simp only [D, S, Pi.sub_apply] at hω ⊢; linarith)
  -- Step 4: D⁴ integrable (bounded on probability space)
  have hD_fourth_int : Integrable (fun ω => D ω ^ 4) μ :=
    (integrable_const (Mμ ^ 4 * (t - s) ^ 4)).mono' (hD_asm.pow 4)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hD_fourth_bdd ω)
  -- Step 5: S⁴ integrable (from helper)
  have hS_fourth_int : Integrable (fun ω => S ω ^ 4) μ :=
    stoch_integral_increment_L4_integrable X hMσ s t hs hst
  -- Step 6: E[D⁴] ≤ Mμ⁴·(t-s)⁴
  have hE_D4 : ∫ ω, D ω ^ 4 ∂μ ≤ Mμ ^ 4 * (t - s) ^ 4 := by
    calc ∫ ω, D ω ^ 4 ∂μ
        ≤ ∫ ω, (Mμ ^ 4 * (t - s) ^ 4 : ℝ) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
            (integrable_const _) (ae_of_all _ fun ω => hD_fourth_bdd ω)
      _ = Mμ ^ 4 * (t - s) ^ 4 := by
          simp [integral_const, Measure.real, measure_univ, ENNReal.toReal_one]
  -- Step 7: E[S⁴] ≤ 3Mσ⁴·(t-s)² (from helper)
  have hE_S4 := stoch_integral_increment_L4_bound X hMσ s t hs hst
  -- Step 8: (a+b)⁴ ≤ 8(a⁴+b⁴)
  have h_fourth_split : ∀ ω,
      (D ω + S ω) ^ 4 ≤ 8 * (D ω ^ 4 + S ω ^ 4) := fun ω => by
    have h := (show Even 4 from ⟨2, rfl⟩).add_pow_le (a := D ω) (b := S ω)
    norm_num at h
    exact h
  have hΔX_fourth_int : Integrable
      (fun ω => (X.process t ω - X.process s ω) ^ 4) μ :=
    ((hD_fourth_int.add hS_fourth_int).const_mul 8).mono'
      ((((X.process_adapted t).mono (F.le_ambient t) le_rfl).aestronglyMeasurable.sub
        ((X.process_adapted s).mono (F.le_ambient s) le_rfl).aestronglyMeasurable).pow 4)
      (hdecomp.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hω]
        exact h_fourth_split ω)
  refine ⟨hΔX_fourth_int, ?_⟩
  calc ∫ ω, (X.process t ω - X.process s ω) ^ 4 ∂μ
      ≤ ∫ ω, (8 * (D ω ^ 4 + S ω ^ 4)) ∂μ := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun ω => by positivity
        · exact ((hD_fourth_int.add hS_fourth_int).const_mul 8)
        · filter_upwards [hdecomp] with ω hω
          rw [hω]; exact h_fourth_split ω
    _ = 8 * (∫ ω, D ω ^ 4 ∂μ + ∫ ω, S ω ^ 4 ∂μ) := by
        rw [integral_const_mul, integral_add hD_fourth_int hS_fourth_int]
    _ ≤ 8 * (Mμ ^ 4 * (t - s) ^ 4 + 3 * Mσ ^ 4 * (t - s) ^ 2) := by
        apply mul_le_mul_of_nonneg_left (add_le_add hE_D4 hE_S4) (by norm_num)

/-- Fourth powers of bounded-coefficient Itô-process increments are integrable. -/
theorem ito_process_increment_L4_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    {Mμ : ℝ} (hMμ : ∀ t ω, |X.drift t ω| ≤ Mμ)
    {Mσ : ℝ} (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω => (X.process t ω - X.process s ω)^4) μ :=
  (ito_process_increment_L4_estimate X hMμ hMσ s t hs hst).1

/-- E[|X(t) - X(s)|⁴] ≤ C · (t - s)² for increments of length at most one. -/
theorem ito_process_increment_L4_bound {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    {Mμ : ℝ} (hMμ : ∀ t ω, |X.drift t ω| ≤ Mμ)
    {Mσ : ℝ} (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hdt : t - s ≤ 1) :
    ∫ ω, (X.process t ω - X.process s ω)^4 ∂μ ≤
    (8 * Mμ^4 + 8 * 3 * Mσ^4) * (t - s)^2 := by
  have h := (ito_process_increment_L4_estimate X hMμ hMσ s t hs hst).2
  have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hst
  have hts4_le_ts2 : (t - s) ^ 4 ≤ (t - s) ^ 2 := by
    calc (t - s) ^ 4 = (t - s) ^ 2 * (t - s) ^ 2 := by ring
      _ ≤ (t - s) ^ 2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith
      _ = (t - s) ^ 2 := mul_one _
  calc
    _ ≤ 8 * (Mμ ^ 4 * (t - s) ^ 4 + 3 * Mσ ^ 4 * (t - s) ^ 2) := h
    _ ≤ 8 * (Mμ ^ 4 * (t - s) ^ 2 + 3 * Mσ ^ 4 * (t - s) ^ 2) := by
      gcongr
    _ = _ := by ring

/-! ## C² Taylor remainder bound

For C² function f with bounded second derivative, the Taylor remainder satisfies:
  |R_i| ≤ 2M · (ΔX_i)²
where R_i = f(x+h) - f(x) - f'(x)h - ½f''(x)h² and M = sup|f''|.

This is cruder than the C³ bound (|R_i| ≤ K|ΔX_i|³) but only needs C² regularity.
The convergence (∑ R_i)² → 0 in L² then follows from Fatou's lemma + the
modulus of continuity of f'' vanishing along process increments. -/

/-- For x ∈ [[a, b]], ‖x - a‖ ≤ ‖b - a‖. -/
private lemma norm_sub_le_of_mem_uIcc {a b x : ℝ} (hx : x ∈ Set.uIcc a b) :
    ‖x - a‖ ≤ ‖b - a‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · calc |x - a| = x - a := abs_of_nonneg (by linarith)
      _ ≤ b - a := by linarith
      _ = |b - a| := (abs_of_nonneg (by linarith)).symm
  · calc |x - a| = -(x - a) := abs_of_nonpos (by linarith)
      _ ≤ -(b - a) := by linarith
      _ = |b - a| := (abs_of_nonpos (by linarith)).symm

/-- First-order Taylor bound for C² functions, without ordering assumption.
    ‖g(b) - g(a) - g'(a)(b-a)‖ ≤ M * (b-a)² where M bounds ‖g''‖.

    Proof: Define h(x) = g(x) - g'(a)·x. Then h'(x) = g'(x) - g'(a),
    and MVT on g' gives |h'(x)| ≤ M·|b-a| on [[a,b]].
    MVT on h then gives |h(b)-h(a)| ≤ M·|b-a|². -/
private lemma c2_first_order_taylor_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x, ‖deriv (deriv g) x‖ ≤ M) (a b : ℝ) :
    ‖g b - g a - deriv g a * (b - a)‖ ≤ M * (b - a) ^ 2 := by
  -- g and g' are differentiable from C²
  have hg_diff : Differentiable ℝ g :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).1
  have hg'_diff : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable_one
  -- g' is Lipschitz: ‖g'(x) - g'(y)‖ ≤ M * ‖x - y‖ (MVT on g' with |g''| ≤ M)
  have hg'_lip : ∀ x y : ℝ, ‖deriv g x - deriv g y‖ ≤ M * ‖x - y‖ :=
    fun x y => Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hg'_diff z) (fun z _ => hM z) convex_univ trivial trivial
  -- For x ∈ [[a,b]]: ‖g'(x) - g'(a)‖ ≤ M * ‖b - a‖
  set c := deriv g a with hc_def
  have hbound : ∀ x ∈ Set.uIcc a b, ‖deriv g x - c‖ ≤ M * ‖b - a‖ := by
    intro x hx
    calc ‖deriv g x - c‖ ≤ M * ‖x - a‖ := hg'_lip x a
      _ ≤ M * ‖b - a‖ := by exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_uIcc hx) hM_nn
  -- Define h(x) = g(x) - c·x, with h'(x) = g'(x) - c
  have hh_diff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun x => g x - c * x) x :=
    fun x _ => (hg_diff x).sub (differentiableAt_id.const_mul c)
  have hh_deriv : ∀ x, deriv (fun x => g x - c * x) x = deriv g x - c := by
    intro x
    have hd : HasDerivAt (fun x => g x - c * x) (deriv g x - c * 1) x :=
      (hg_diff x).hasDerivAt.sub ((hasDerivAt_id x).const_mul c)
    simp only [mul_one] at hd
    exact hd.deriv
  have hh_bound : ∀ x ∈ Set.uIcc a b,
      ‖deriv (fun x => g x - c * x) x‖ ≤ M * ‖b - a‖ := by
    intro x hx; rw [hh_deriv x]; exact hbound x hx
  -- Apply MVT to h on [[a,b]]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hh_diff hh_bound
    (convex_uIcc a b) Set.left_mem_uIcc Set.right_mem_uIcc
  -- Simplify: h(b) - h(a) = g(b) - g(a) - c·(b - a)
  have hsimp : (fun x => g x - c * x) b - (fun x => g x - c * x) a =
      g b - g a - c * (b - a) := by ring
  rw [hsimp] at hmvt
  -- Convert M * ‖b-a‖ * ‖b-a‖ to M * (b-a)²
  calc ‖g b - g a - deriv g a * (b - a)‖
      = ‖g b - g a - c * (b - a)‖ := by rfl
    _ ≤ M * ‖b - a‖ * ‖b - a‖ := hmvt
    _ = M * (‖b - a‖ * ‖b - a‖) := by ring
    _ = M * ‖b - a‖ ^ 2 := by rw [sq]
    _ = M * (b - a) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]

/-- Second-order spatial Taylor remainder on one uniform-partition interval. -/
noncomputable def uniformTaylorRemainderTerm {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (t : ℝ) (n : ℕ) (i : Fin (n + 1)) (ω : Ω) : ℝ :=
  f (↑(i : ℕ) * t / ↑(n + 1))
      (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω) -
    f (↑(i : ℕ) * t / ↑(n + 1))
      (X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) -
    deriv (fun x => f (↑(i : ℕ) * t / ↑(n + 1)) x)
      (X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) *
      (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
       X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) -
    (1 : ℝ) / 2 *
      deriv (deriv (fun x => f (↑(i : ℕ) * t / ↑(n + 1)) x))
        (X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) *
      (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
       X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2

/-- Sum of second-order spatial Taylor remainders over a uniform partition. -/
noncomputable def uniformTaylorRemainderSum {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (t : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin (n + 1), uniformTaylorRemainderTerm X f t n i ω

/-- C² Taylor bound: `|R(x,h)| ≤ 2M h²` where `M` bounds `|f''|`. -/
private lemma taylor_C2_bound_partition_term
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ)
    (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    {Mf'' : ℝ} (hMf''_nn : 0 ≤ Mf'')
    (hMf'' : ∀ t x, |deriv (deriv (fun x => f t x)) x| ≤ Mf'')
    (t : ℝ) (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :
    |uniformTaylorRemainderTerm X f t n i ω| ≤
    2 * Mf'' *
      (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
       X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2 := by
  unfold uniformTaylorRemainderTerm
  -- Abbreviations
  set t_i := ↑(i : ℕ) * t / ↑(n + 1)
  set x₀ := X.process t_i ω
  set x₁ := X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω
  set Δx := x₁ - x₀
  set g := fun x => f t_i x
  -- g is C² with |g''| ≤ Mf''
  have hg_cd : ContDiff ℝ 2 g := hf_x t_i
  have hg''_bdd : ∀ x, ‖deriv (deriv g) x‖ ≤ Mf'' := by
    intro x; rw [Real.norm_eq_abs]; exact hMf'' t_i x
  -- First-order Taylor bound: |g(x₁) - g(x₀) - g'(x₀)·Δx| ≤ Mf'' · Δx²
  have h_taylor := c2_first_order_taylor_bound hg_cd hMf''_nn hg''_bdd x₀ x₁
  -- Bound on g''(x₀): |g''(x₀)| ≤ Mf''
  have h_g''_at := hMf'' t_i x₀
  -- Triangle inequality: |A - B| ≤ |A| + |B|
  -- where A = g(x₁) - g(x₀) - g'(x₀)·Δx, B = ½·g''(x₀)·Δx²
  have h_triangle : |g x₁ - g x₀ - deriv g x₀ * Δx - 1 / 2 * deriv (deriv g) x₀ * Δx ^ 2|
      ≤ |g x₁ - g x₀ - deriv g x₀ * Δx| + |1 / 2 * deriv (deriv g) x₀ * Δx ^ 2| := by
    have heq : g x₁ - g x₀ - deriv g x₀ * Δx - 1 / 2 * deriv (deriv g) x₀ * Δx ^ 2 =
        (g x₁ - g x₀ - deriv g x₀ * Δx) + (-(1 / 2 * deriv (deriv g) x₀ * Δx ^ 2)) := by ring
    rw [heq]
    set p := g x₁ - g x₀ - deriv g x₀ * Δx
    set q := 1 / 2 * deriv (deriv g) x₀ * Δx ^ 2
    calc |p + (-q)| ≤ |p| + |-q| := by
            rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
            exact norm_add_le p (-q)
      _ = |p| + |q| := by rw [abs_neg]
  -- Bound second term: |½·g''(x₀)·Δx²| ≤ Mf''/2 · Δx²
  have h_g''_g : |deriv (deriv g) x₀| ≤ Mf'' := h_g''_at
  have h_second : |1 / 2 * deriv (deriv g) x₀ * Δx ^ 2| ≤ Mf'' / 2 * Δx ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |1 / 2| * |deriv (deriv g) x₀| * |Δx ^ 2|
        = 1 / 2 * |deriv (deriv g) x₀| * |Δx ^ 2| := by
          rw [abs_of_nonneg (by norm_num : (1 : ℝ) / 2 ≥ 0)]
      _ ≤ 1 / 2 * Mf'' * |Δx ^ 2| := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left h_g''_g (by norm_num)
          · exact abs_nonneg _
      _ = 1 / 2 * Mf'' * Δx ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]
      _ = Mf'' / 2 * Δx ^ 2 := by ring
  -- Bound first term: ‖g(x₁) - g(x₀) - g'(x₀)·Δx‖ ≤ Mf'' · Δx²
  have h_first : |g x₁ - g x₀ - deriv g x₀ * Δx| ≤ Mf'' * Δx ^ 2 := by
    rw [← Real.norm_eq_abs]; exact h_taylor
  -- Combine: ≤ Mf''·Δx² + Mf''/2·Δx² = 3/2·Mf''·Δx² ≤ 2·Mf''·Δx²
  calc |g x₁ - g x₀ - deriv g x₀ * Δx - 1 / 2 * deriv (deriv g) x₀ * Δx ^ 2|
      ≤ |g x₁ - g x₀ - deriv g x₀ * Δx| +
        |1 / 2 * deriv (deriv g) x₀ * Δx ^ 2| := h_triangle
    _ ≤ Mf'' * Δx ^ 2 + Mf'' / 2 * Δx ^ 2 := add_le_add h_first h_second
    _ = 3 / 2 * Mf'' * Δx ^ 2 := by ring
    _ ≤ 2 * Mf'' * Δx ^ 2 := by nlinarith [sq_nonneg Δx]

/-- The squared Taylor-remainder sum is controlled by the squared discrete
quadratic-variation sum. -/
private lemma uniformTaylorRemainderSum_sq_le
    {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    {Mf'' : ℝ} (hMf''_nn : 0 ≤ Mf'')
    (hMf'' : ∀ t x, |deriv (deriv (fun x => f t x)) x| ≤ Mf'')
    (t : ℝ) (n : ℕ) (ω : Ω) :
    (uniformTaylorRemainderSum X f t n ω) ^ 2 ≤
      (2 * Mf'') ^ 2 * (∑ i : Fin (n + 1),
        (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
         X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2) ^ 2 := by
  have hsum : |uniformTaylorRemainderSum X f t n ω| ≤
      2 * Mf'' * ∑ i : Fin (n + 1),
        (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
         X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2 := by
    calc
      _ ≤ ∑ i : Fin (n + 1), |uniformTaylorRemainderTerm X f t n i ω| := by
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n + 1), 2 * Mf'' *
          (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
           X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          taylor_C2_bound_partition_term X f hf_x hMf''_nn hMf'' t n i ω
      _ = _ := by rw [← Finset.mul_sum]
  rw [← sq_abs (uniformTaylorRemainderSum X f t n ω)]
  calc
    |uniformTaylorRemainderSum X f t n ω| ^ 2
        ≤ (2 * Mf'' * ∑ i : Fin (n + 1),
          (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
           X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsum 2
    _ = _ := by ring

/-! ## Abstract Fatou squeeze helper for L² convergence

Abstracts the Fatou squeeze argument used in taylor_remainder_L2_convergence
to avoid repeating the enormous Taylor/QV expressions. -/

/-- **Abstract Fatou squeeze for dominated L² convergence**.

    Given: fₖ ≥ 0 with fₖ ≤ Cf · Sₖ², fₖ → 0 a.e., Sₖ → QV a.e.,
    ∫(Sₖ - QV)² → 0, and integrability conditions,
    concludes ∫fₖ → 0.

    Proof: Fatou squeeze with gₖ = 2Cf(Sₖ-QV)² + 2Cf·QV² → G = 2Cf·QV². -/
theorem abstract_fatou_squeeze_L2 [IsProbabilityMeasure μ]
    {fk Sk : ℕ → Ω → ℝ} {QV : Ω → ℝ} {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfk_nn : ∀ k ω, 0 ≤ fk k ω)
    (hfk_dom : ∀ k ω, fk k ω ≤ Cf * (Sk k ω) ^ 2)
    (hfk_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun k => fk k ω) atTop (nhds 0))
    (hSk_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun k => Sk k ω) atTop (nhds (QV ω)))
    (hSk_L2 : Filter.Tendsto (fun k => ∫ ω, (Sk k ω - QV ω) ^ 2 ∂μ) atTop (nhds 0))
    (hfk_int : ∀ k, Integrable (fk k) μ)
    (hSk_diff_int : ∀ k, Integrable (fun ω => (Sk k ω - QV ω) ^ 2) μ)
    (hQV_sq_int : Integrable (fun ω => QV ω ^ 2) μ) :
    Filter.Tendsto (fun k => ∫ ω, fk k ω ∂μ) atTop (nhds 0) := by
  apply fatou_squeeze_tendsto_zero
    (g := fun k ω => 2 * Cf * (Sk k ω - QV ω) ^ 2 + 2 * Cf * QV ω ^ 2)
    (G := fun ω => 2 * Cf * QV ω ^ 2)
  -- hf_nn
  · exact hfk_nn
  -- hfg: f_k ≤ g_k
  · intro k ω
    have h1 := hfk_dom k ω
    have h2 : (Sk k ω) ^ 2 ≤ 2 * (Sk k ω - QV ω) ^ 2 + 2 * QV ω ^ 2 := by
      nlinarith [sq_nonneg (Sk k ω - 2 * QV ω)]
    calc fk k ω ≤ Cf * (Sk k ω) ^ 2 := h1
      _ ≤ Cf * (2 * (Sk k ω - QV ω) ^ 2 + 2 * QV ω ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hCf
      _ = 2 * Cf * (Sk k ω - QV ω) ^ 2 + 2 * Cf * QV ω ^ 2 := by ring
  -- hf_ae
  · exact hfk_ae
  -- hg_ae: g_k → G a.e.
  · filter_upwards [hSk_ae] with ω hω
    have h1 : Filter.Tendsto (fun k => (Sk k ω - QV ω) ^ 2) atTop (nhds 0) := by
      have hc : Filter.Tendsto (fun _ : ℕ => QV ω) atTop (nhds (QV ω)) :=
        tendsto_const_nhds
      have h := (hω.sub hc).pow 2
      simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] at h; exact h
    have h2 := h1.const_mul (2 * Cf)
    rw [mul_zero] at h2
    convert h2.add tendsto_const_nhds using 1; ring_nf
  -- hf_int
  · exact hfk_int
  -- hg_int
  · intro k
    exact ((hSk_diff_int k).const_mul (2 * Cf)).add (hQV_sq_int.const_mul (2 * Cf))
  -- hG_int
  · exact hQV_sq_int.const_mul (2 * Cf)
  -- hg_tend: ∫g_k → ∫G
  · have h_first := hSk_L2.const_mul (2 * Cf)
    rw [mul_zero] at h_first
    have h_tend : Filter.Tendsto
        (fun k => 2 * Cf * ∫ ω, (Sk k ω - QV ω) ^ 2 ∂μ + ∫ ω, 2 * Cf * QV ω ^ 2 ∂μ)
        atTop (nhds (0 + ∫ ω, 2 * Cf * QV ω ^ 2 ∂μ)) :=
      h_first.add tendsto_const_nhds
    rw [zero_add] at h_tend
    refine h_tend.congr (fun k => ?_)
    rw [← integral_const_mul, ← integral_add
      ((hSk_diff_int k).const_mul _) (hQV_sq_int.const_mul _)]

/-! ## Integrability infrastructure for Fatou squeeze

Helper lemmas providing integrability of discrete QV sums squared, QV², etc.
Needed for the abstract Fatou squeeze in `taylor_remainder_L2_convergence`. -/

/-- Process values are AEStronglyMeasurable (from adapted + sub-σ-algebra). -/
lemma process_aesm {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (t : ℝ) :
    AEStronglyMeasurable (X.process t) μ :=
  ((X.process_adapted t).mono (F.le_ambient t) le_rfl).aestronglyMeasurable

/-- Discrete QV sum is AEStronglyMeasurable. -/
lemma discrete_qv_aesm {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (t : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun ω =>
      ∑ i : Fin (n + 1),
        (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
         X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2) μ := by
  have h := aestronglyMeasurable_sum (μ := μ) Finset.univ
    (f := fun (i : Fin (n + 1)) (ω : Ω) =>
      (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
       X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2)
    (fun i _ => ((process_aesm X _).sub (process_aesm X _)).pow 2)
  exact h.congr (ae_of_all _ fun ω => Finset.sum_apply ω Finset.univ _)

/-- Discrete QV sum squared is integrable: (∑(ΔXᵢ)²)² ∈ L¹.
    Proof: Cauchy-Schwarz gives (∑aᵢ)² ≤ (n+1)·∑aᵢ², then each (ΔXᵢ)⁴ is
    integrable from quartic bounds. -/
lemma discrete_qv_sq_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    {Mμ : ℝ} (hMμ : ∀ t ω, |X.drift t ω| ≤ Mμ)
    {Mσ : ℝ} (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    (t : ℝ) (ht : 0 < t) (n : ℕ) :
    Integrable (fun ω =>
      (∑ i : Fin (n + 1),
        (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
         X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2) ^ 2) μ := by
  -- Cauchy-Schwarz: (∑aᵢ)² ≤ (n+1)·∑aᵢ²
  have hCS : ∀ ω, (∑ i : Fin (n + 1),
      (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
       X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2) ^ 2 ≤
      ↑(n + 1) * ∑ i : Fin (n + 1),
        (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
         X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 4 := by
    intro ω
    have h := @sq_sum_le_card_mul_sum_sq _ ℝ _ _ _ _ Finset.univ
      (fun i : Fin (n + 1) =>
        (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
         X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    calc (∑ i, (X.process _ ω - X.process _ ω) ^ 2) ^ 2
        ≤ ↑(n + 1) * ∑ i,
          ((X.process _ ω - X.process _ ω) ^ 2) ^ 2 := h
      _ = ↑(n + 1) * ∑ i,
          (X.process _ ω - X.process _ ω) ^ 4 := by
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  -- Each (ΔXᵢ)⁴ is integrable
  have hΔX4_int : ∀ i : Fin (n + 1),
      Integrable (fun ω => (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
        X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 4) μ := by
    intro i
    have hi_lt := i.isLt
    have hn_pos : (0 : ℝ) < ↑(n + 1) := by positivity
    exact ito_process_increment_L4_integrable X hMμ hMσ _ _
      (by positivity)
      (by apply div_le_div_of_nonneg_right _ hn_pos.le; linarith)
  -- Sum of integrable is integrable
  have hsum_int : Integrable (fun ω => ∑ i : Fin (n + 1),
      (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
       X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 4) μ :=
    integrable_finset_sum _ fun i _ => hΔX4_int i
  -- Dominate: (∑aᵢ)² ≤ (n+1)·∑aᵢ² ≤ integrable
  exact (hsum_int.const_mul _).mono' ((discrete_qv_aesm X t n).pow 2)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hCS ω)

/-- (discrete_QV - QV)² is integrable.
    Proof: (S-Q)² ≤ 2S² + 2Q², both integrable. -/
lemma qv_diff_sq_integrable {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    {Mμ : ℝ} (hMμ : ∀ t ω, |X.drift t ω| ≤ Mμ)
    {Mσ : ℝ} (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    (t : ℝ) (ht : 0 < t) (n : ℕ) :
    Integrable (fun ω =>
      (∑ i : Fin (n + 1),
        (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
         X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2 -
       X.quadraticVariation t ω) ^ 2) μ := by
  have h_dom : ∀ ω, (∑ i : Fin (n + 1),
      (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
       X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2 -
     X.quadraticVariation t ω) ^ 2 ≤
    2 * (∑ i : Fin (n + 1),
      (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
       X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2) ^ 2 +
    2 * (X.quadraticVariation t ω) ^ 2 := by
    intro ω; nlinarith [sq_nonneg
      (∑ i : Fin (n + 1), (X.process ((↑(i : ℕ) + 1) * t / ↑(n + 1)) ω -
       X.process (↑(i : ℕ) * t / ↑(n + 1)) ω) ^ 2 +
       X.quadraticVariation t ω)]
  exact ((discrete_qv_sq_integrable X hMμ hMσ t ht n).const_mul 2 |>.add
    ((X.quadraticVariation_sq_integrable hMσ
      X.diffusion_jointly_measurable t ht.le).const_mul 2)).mono'
    (((discrete_qv_aesm X t n).sub
      (X.diffusion_sq_integral_integrable t ht.le).aestronglyMeasurable).pow 2)
    (ae_of_all _ fun ω => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact h_dom ω)

/-- Measurability of the uniform Taylor-remainder sum. -/
private lemma uniformTaylorRemainderSum_aesm
    {F : Filtration Ω ℝ}
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
  (t : ℝ) (n : ℕ) :
    AEStronglyMeasurable (uniformTaylorRemainderSum X f t n) μ := by
  unfold uniformTaylorRemainderSum
  refine (aestronglyMeasurable_sum Finset.univ (fun i _ => ?_)).congr
    (ae_of_all _ fun ω => Finset.sum_apply ω Finset.univ _)
  let ti := ↑(i : ℕ) * t / ↑(n + 1)
  have hXi := process_aesm X ti
  have hXi1 := process_aesm X ((↑(i : ℕ) + 1) * t / ↑(n + 1))
  have hΔX := hXi1.sub hXi
  have hf0 := (hf_x ti).continuous.comp_aestronglyMeasurable hXi
  have hf1 := (hf_x ti).continuous.comp_aestronglyMeasurable hXi1
  have hf' := (hf_x ti).continuous_deriv
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2) |>.comp_aestronglyMeasurable hXi
  have hf'' := ((contDiff_succ_iff_deriv.mp (hf_x ti)).2.2).continuous_deriv le_rfl
      |>.comp_aestronglyMeasurable hXi
  exact ((hf1.sub hf0).sub (hf'.mul hΔX)).sub
    ((hf''.const_mul _).mul (hΔX.pow 2))

/-- Square-integrability of the uniform Taylor-remainder sum. -/
private lemma uniformTaylorRemainderSum_sq_integrable
    {F : Filtration Ω ℝ} [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ) (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    {Mμ : ℝ} (hMμ : ∀ t ω, |X.drift t ω| ≤ Mμ)
    {Mσ : ℝ} (hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    {Mf'' : ℝ} (hMf''_nn : 0 ≤ Mf'')
    (hMf'' : ∀ t x, |deriv (deriv (fun x => f t x)) x| ≤ Mf'')
    (t : ℝ) (ht : 0 < t) (n : ℕ) :
    Integrable (fun ω => (uniformTaylorRemainderSum X f t n ω) ^ 2) μ :=
  ((discrete_qv_sq_integrable X hMμ hMσ t ht n).const_mul _).mono'
    ((uniformTaylorRemainderSum_aesm X f hf_x t n).pow 2)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact uniformTaylorRemainderSum_sq_le X f hf_x hMf''_nn hMf'' t n ω)

set_option maxHeartbeats 1600000 in
/-- Taylor remainder L² convergence summed over partition intervals.

    With C² regularity and bounded second derivative, the sum of Taylor remainders
    Σ R_i → 0 in L², where R_i = f(x + ΔX) - f(x) - f'(x)ΔX - (1/2)f''(x)(ΔX)².

    **Proof**: subsequence extraction from QV convergence followed by the
    abstract Fatou squeeze. -/
theorem taylor_remainder_L2_convergence {F : Filtration Ω ℝ}
    [IsProbabilityMeasure μ]
    (X : ItoProcessModel F μ)
    (f : ℝ → ℝ → ℝ)
    (hf_x : ∀ t, ContDiff ℝ 2 (fun x => f t x))
    {Mμ : ℝ} (_hMμ : ∀ t ω, |X.drift t ω| ≤ Mμ)
    {Mσ : ℝ} (_hMσ : ∀ t ω, |X.diffusion t ω| ≤ Mσ)
    {Mf'' : ℝ} (hMf'' : ∀ t x, |deriv (deriv (fun x => f t x)) x| ≤ Mf'')
    (hf''_cont : Continuous (fun p : ℝ × ℝ => deriv (deriv (fun x => f p.1 x)) p.2))
    (t : ℝ) (ht : 0 < t) :
    Filter.Tendsto
      (fun n => ∫ ω, (uniformTaylorRemainderSum X f t n ω) ^ 2 ∂μ)
      atTop (nhds 0) := by
  have hMf''_nn : 0 ≤ Mf'' := by
    have := hMf'' 0 0; linarith [abs_nonneg (deriv (deriv (fun x => f 0 x)) 0)]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  -- Step A: QV L² convergence along ns, then extract a.e. subseq
  have h_qv_L2_ns := (ito_process_discrete_qv_L2_convergence X _hMμ _hMσ t ht).comp hns
  -- Step B: extract an a.e.-convergent subsequence from L² convergence.
  have h_ae_subseq : ∃ (ms : ℕ → ℕ), StrictMono ms ∧
      ∀ᵐ ω ∂μ, Filter.Tendsto (fun k =>
        ∑ i : Fin (ns (ms k) + 1),
          (X.process ((↑(i : ℕ) + 1) * t / ↑(ns (ms k) + 1)) ω -
           X.process (↑(i : ℕ) * t / ↑(ns (ms k) + 1)) ω) ^ 2)
        atTop (nhds (X.quadraticVariation t ω)) :=
    L2_to_ae_subseq h_qv_L2_ns
      (fun n => qv_diff_sq_integrable X _hMμ _hMσ t ht (ns n))
      (fun n => discrete_qv_aesm X t (ns n))
      (X.diffusion_sq_integral_integrable t ht.le).aestronglyMeasurable
  obtain ⟨ms, hms, h_qv_ae⟩ := h_ae_subseq
  have h_taylor_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun k =>
      (uniformTaylorRemainderSum X f t (ns (ms k)) ω) ^ 2)
      atTop (nhds 0) := by
    simpa only [uniformTaylorRemainderSum, uniformTaylorRemainderTerm] using
      taylor_remainders_ae_tendsto_zero X f hf_x hMf'' hf''_cont t ht
        (fun k => ns (ms k)) (hns.comp hms.tendsto_atTop) h_qv_ae
  have h_qv_L2_nsms := h_qv_L2_ns.comp hms.tendsto_atTop
  refine ⟨ms, abstract_fatou_squeeze_L2 (sq_nonneg (2 * Mf''))
    (fun _ _ => sq_nonneg _)
    (fun k ω => uniformTaylorRemainderSum_sq_le X f hf_x hMf''_nn hMf''
      t (ns (ms k)) ω)
    h_taylor_ae h_qv_ae h_qv_L2_nsms
    (fun k => uniformTaylorRemainderSum_sq_integrable X f hf_x
      _hMμ _hMσ hMf''_nn hMf'' t ht (ns (ms k)))
    (fun k => qv_diff_sq_integrable X _hMμ _hMσ t ht (ns (ms k)))
    (X.quadraticVariation_sq_integrable _hMσ
      X.diffusion_jointly_measurable t ht.le)⟩

end SPDE
