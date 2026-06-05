/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.ProductL2Convergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated Integral Product Convergence

If Fₙ → f and Gₙ → g in L²([0,t] × Ω), then E[∫₀ᵗ Fₙ·Gₙ] → E[∫₀ᵗ f·g].

## Main Results

- `bounded_integrable_prod`: bounded jointly measurable → integrable on product
- `iterated_product_integral_tendsto`: main convergence theorem
-/

open MeasureTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bounded jointly measurable functions are integrable on a finite product measure. -/
theorem bounded_integrable_prod {t : ℝ} [IsFiniteMeasure μ]
    {f : ℝ → Ω → ℝ}
    (hf_jm : Measurable (Function.uncurry f))
    (hf_bdd : ∃ C, ∀ s ω, |f s ω| ≤ C) :
    Integrable (fun p : ℝ × Ω => f p.1 p.2)
      ((volume.restrict (Icc 0 t)).prod μ) := by
  obtain ⟨C, hC⟩ := hf_bdd
  haveI : Fact (volume (Icc 0 t) < ⊤) := ⟨measure_Icc_lt_top⟩
  apply (integrable_const C).mono' hf_jm.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs]
  dsimp [Function.uncurry]
  exact hC p.1 p.2

/-- Squared bounded jointly measurable functions are integrable on a finite product measure. -/
theorem bounded_sq_integrable_prod {t : ℝ} [IsFiniteMeasure μ]
    {f : ℝ → Ω → ℝ}
    (hf_jm : Measurable (Function.uncurry f))
    (hf_bdd : ∃ C, ∀ s ω, |f s ω| ≤ C) :
    Integrable (fun p : ℝ × Ω => (f p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 t)).prod μ) := by
  obtain ⟨C, hC⟩ := hf_bdd
  haveI : Fact (volume (Icc 0 t) < ⊤) := ⟨measure_Icc_lt_top⟩
  apply (integrable_const (C ^ 2)).mono' (hf_jm.pow_const 2).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_pow]
  dsimp [Function.uncurry]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC p.1 p.2) 2

/-- Difference of bounded and L² function has square integrable on product measure. -/
theorem diff_sq_integrable_prod {t : ℝ} [IsFiniteMeasure μ]
    {f g : ℝ → Ω → ℝ}
    (hf_jm : Measurable (Function.uncurry f))
    (hg_jm : Measurable (Function.uncurry g))
    (hf_bdd : ∃ C, ∀ s ω, |f s ω| ≤ C)
    (hg_sq : Integrable (fun p : ℝ × Ω => (g p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 t)).prod μ)) :
    Integrable (fun p : ℝ × Ω => (f p.1 p.2 - g p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 t)).prod μ) := by
  have hf_sq := bounded_sq_integrable_prod (μ := μ) (t := t) hf_jm hf_bdd
  apply ((hf_sq.add hg_sq).const_mul 2).mono'
    ((hf_jm.sub hg_jm).pow_const 2).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  dsimp [Function.uncurry]
  have h : (f p.1 p.2 - g p.1 p.2) ^ 2 ≤
      2 * ((f p.1 p.2) ^ 2 + (g p.1 p.2) ^ 2) := by nlinarith [sq_nonneg (f p.1 p.2 + g p.1 p.2)]
  linarith

/-- Multiplication by a fixed bounded jointly measurable function preserves
product-space `L²` convergence. The result also supplies integrability of every
multiplied squared error. -/
theorem bounded_multiplier_L2
    [SFinite μ] {t : ℝ} {h g : ℝ → Ω → ℝ} {F : ℕ → ℝ → Ω → ℝ}
    (hh_jm : Measurable (Function.uncurry h))
    (hg_jm : Measurable (Function.uncurry g))
    (hF_jm : ∀ n, Measurable (Function.uncurry (F n)))
    (hh_bdd : ∃ C, ∀ s ω, |h s ω| ≤ C)
    (hbase_int : ∀ n, Integrable (fun p : ℝ × Ω =>
      (F n p.1 p.2 - g p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 t)).prod μ))
    (hbase_tendsto : Tendsto (fun n => ∫ ω, ∫ s in Icc 0 t,
      (F n s ω - g s ω) ^ 2 ∂volume ∂μ) atTop (nhds 0)) :
    (∀ n, Integrable (fun p : ℝ × Ω =>
      (h p.1 p.2 * F n p.1 p.2 - h p.1 p.2 * g p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 t)).prod μ)) ∧
    Tendsto (fun n => ∫ ω, ∫ s in Icc 0 t,
      (h s ω * F n s ω - h s ω * g s ω) ^ 2
      ∂volume ∂μ) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hh_bdd
  let D := |C|
  have hbound : ∀ n (p : ℝ × Ω),
      (h p.1 p.2 * F n p.1 p.2 - h p.1 p.2 * g p.1 p.2) ^ 2 ≤
        D ^ 2 * (F n p.1 p.2 - g p.1 p.2) ^ 2 := by
    intro n p
    have hh : |h p.1 p.2| ≤ D :=
      (hC p.1 p.2).trans (le_abs_self C)
    have hsq : (h p.1 p.2) ^ 2 ≤ D ^ 2 := by
      nlinarith [sq_abs (h p.1 p.2), abs_nonneg (h p.1 p.2)]
    rw [show h p.1 p.2 * F n p.1 p.2 -
        h p.1 p.2 * g p.1 p.2 =
        h p.1 p.2 * (F n p.1 p.2 - g p.1 p.2) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have herr_int : ∀ n, Integrable (fun p : ℝ × Ω =>
      (h p.1 p.2 * F n p.1 p.2 - h p.1 p.2 * g p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 t)).prod μ) := by
    intro n
    apply ((hbase_int n).const_mul (D ^ 2)).mono'
    · exact (((hh_jm.mul (hF_jm n)).sub (hh_jm.mul hg_jm)).pow_const 2)
        |>.aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound n p
  refine ⟨herr_int, ?_⟩
  let ν := (volume.restrict (Icc 0 t)).prod μ
  have hbase_prod : Tendsto (fun n => ∫ p : ℝ × Ω,
      (F n p.1 p.2 - g p.1 p.2) ^ 2 ∂ν) atTop (nhds 0) := by
    have heq :
        (fun n => ∫ p : ℝ × Ω,
          (F n p.1 p.2 - g p.1 p.2) ^ 2 ∂ν) =
        (fun n => ∫ ω, ∫ s in Icc 0 t,
          (F n s ω - g s ω) ^ 2 ∂volume ∂μ) := by
      funext n
      exact integral_prod_symm _ (hbase_int n)
    rw [heq]
    exact hbase_tendsto
  have herr_prod : Tendsto (fun n => ∫ p : ℝ × Ω,
      (h p.1 p.2 * F n p.1 p.2 -
        h p.1 p.2 * g p.1 p.2) ^ 2 ∂ν) atTop (nhds 0) := by
    apply squeeze_zero
    · exact fun n => integral_nonneg fun p => sq_nonneg _
    · intro n
      exact integral_mono_of_nonneg
        (ae_of_all _ fun p => sq_nonneg _)
        ((hbase_int n).const_mul (D ^ 2))
        (ae_of_all _ fun p => hbound n p)
    · simpa only [integral_const_mul, mul_zero] using
        tendsto_const_nhds.mul hbase_prod
  have heq :
      (fun n => ∫ ω, ∫ s in Icc 0 t,
        (h s ω * F n s ω - h s ω * g s ω) ^ 2
        ∂volume ∂μ) =
      (fun n => ∫ p : ℝ × Ω,
        (h p.1 p.2 * F n p.1 p.2 -
          h p.1 p.2 * g p.1 p.2) ^ 2 ∂ν) := by
    funext n
    exact (integral_prod_symm _ (herr_int n)).symm
  rw [heq]
  exact herr_prod

/-- Iterated integral product convergence from L² convergence on [0,t] × Ω. -/
theorem iterated_product_integral_tendsto [IsProbabilityMeasure μ]
    {f g : ℝ → Ω → ℝ} {F G : ℕ → ℝ → Ω → ℝ}
    {t : ℝ} (_ht : 0 ≤ t)
    (hf_jm : Measurable (Function.uncurry f))
    (hg_jm : Measurable (Function.uncurry g))
    (hF_jm : ∀ n, Measurable (Function.uncurry (F n)))
    (hG_jm : ∀ n, Measurable (Function.uncurry (G n)))
    (hf_sq_prod : Integrable (fun p : ℝ × Ω => (f p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 t)).prod μ))
    (hg_sq_prod : Integrable (fun p : ℝ × Ω => (g p.1 p.2) ^ 2)
      ((volume.restrict (Icc 0 t)).prod μ))
    (hF_bdd : ∀ n, ∃ C, ∀ s ω, |F n s ω| ≤ C)
    (hG_bdd : ∀ n, ∃ C, ∀ s ω, |G n s ω| ≤ C)
    (hF_conv : Tendsto (fun n => ∫ ω, (∫ s in Icc 0 t,
      (F n s ω - f s ω) ^ 2 ∂volume) ∂μ) atTop (nhds 0))
    (hG_conv : Tendsto (fun n => ∫ ω, (∫ s in Icc 0 t,
      (G n s ω - g s ω) ^ 2 ∂volume) ∂μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, (∫ s in Icc 0 t,
      F n s ω * G n s ω ∂volume) ∂μ) atTop
      (nhds (∫ ω, (∫ s in Icc 0 t, f s ω * g s ω ∂volume) ∂μ)) := by
  set ν := (volume.restrict (Icc 0 t)).prod μ with hν
  haveI : Fact (volume (Icc 0 t) < ⊤) := ⟨measure_Icc_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict (Icc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hFG_prod : ∀ n, Integrable (fun p : ℝ × Ω => F n p.1 p.2 * G n p.1 p.2) ν := by
    intro n
    obtain ⟨C₁, hC₁⟩ := hF_bdd n
    obtain ⟨C₂, hC₂⟩ := hG_bdd n
    apply (integrable_const (C₁ * C₂)).mono' ((hF_jm n).mul (hG_jm n)).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul]
    dsimp [Function.uncurry]
    exact mul_le_mul (hC₁ p.1 p.2) (hC₂ p.1 p.2) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hC₁ p.1 p.2))
  have hfg_prod : Integrable (fun p : ℝ × Ω => f p.1 p.2 * g p.1 p.2) ν := by
    apply (hf_sq_prod.add hg_sq_prod).mono' (hf_jm.mul hg_jm).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply]
    dsimp [Function.uncurry]
    nlinarith [sq_nonneg (|f p.1 p.2| - |g p.1 p.2|),
      sq_abs (f p.1 p.2), sq_abs (g p.1 p.2)]
  have hFsub_sq_prod : ∀ n,
      Integrable (fun p : ℝ × Ω => (F n p.1 p.2 - f p.1 p.2) ^ 2) ν :=
    fun n => diff_sq_integrable_prod (hF_jm n) hf_jm (hF_bdd n) hf_sq_prod
  have hGsub_sq_prod : ∀ n,
      Integrable (fun p : ℝ × Ω => (G n p.1 p.2 - g p.1 p.2) ^ 2) ν :=
    fun n => diff_sq_integrable_prod (hG_jm n) hg_jm (hG_bdd n) hg_sq_prod
  have hcross : ∀ n, Integrable (fun p : ℝ × Ω =>
      (F n p.1 p.2 - f p.1 p.2) * (G n p.1 p.2 - g p.1 p.2)) ν := by
    intro n
    apply ((hFsub_sq_prod n).add (hGsub_sq_prod n)).mono'
      (((hF_jm n).sub hf_jm).mul ((hG_jm n).sub hg_jm)).aestronglyMeasurable
    filter_upwards with p
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    dsimp [Function.uncurry]
    nlinarith [sq_nonneg (|F n p.1 p.2 - f p.1 p.2| - |G n p.1 p.2 - g p.1 p.2|),
      sq_abs (F n p.1 p.2 - f p.1 p.2), sq_abs (G n p.1 p.2 - g p.1 p.2)]
  have hFg : ∀ n, Integrable (fun p : ℝ × Ω =>
      (F n p.1 p.2 - f p.1 p.2) * g p.1 p.2) ν := by
    intro n
    apply ((hFsub_sq_prod n).add hg_sq_prod).mono'
      (((hF_jm n).sub hf_jm).mul hg_jm).aestronglyMeasurable
    filter_upwards with p
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    dsimp [Function.uncurry]
    nlinarith [sq_nonneg (|F n p.1 p.2 - f p.1 p.2| - |g p.1 p.2|),
      sq_abs (F n p.1 p.2 - f p.1 p.2), sq_abs (g p.1 p.2)]
  have hfG : ∀ n, Integrable (fun p : ℝ × Ω =>
      f p.1 p.2 * (G n p.1 p.2 - g p.1 p.2)) ν := by
    intro n
    apply (hf_sq_prod.add (hGsub_sq_prod n)).mono'
      (hf_jm.mul ((hG_jm n).sub hg_jm)).aestronglyMeasurable
    filter_upwards with p
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    dsimp [Function.uncurry]
    nlinarith [sq_nonneg (|f p.1 p.2| - |G n p.1 p.2 - g p.1 p.2|),
      sq_abs (f p.1 p.2), sq_abs (G n p.1 p.2 - g p.1 p.2)]
  have hF_conv_prod : Tendsto
      (fun n => ∫ p, (F n p.1 p.2 - f p.1 p.2) ^ 2 ∂ν) atTop (nhds 0) := by
    have h_eq : ∀ n, ∫ p, (F n p.1 p.2 - f p.1 p.2) ^ 2 ∂ν =
        ∫ ω, (∫ s in Icc 0 t, (F n s ω - f s ω) ^ 2 ∂volume) ∂μ := by
      intro n; exact integral_prod_symm _ (hFsub_sq_prod n)
    simp_rw [h_eq]; exact hF_conv
  have hG_conv_prod : Tendsto
      (fun n => ∫ p, (G n p.1 p.2 - g p.1 p.2) ^ 2 ∂ν) atTop (nhds 0) := by
    have h_eq : ∀ n, ∫ p, (G n p.1 p.2 - g p.1 p.2) ^ 2 ∂ν =
        ∫ ω, (∫ s in Icc 0 t, (G n s ω - g s ω) ^ 2 ∂volume) ∂μ := by
      intro n; exact integral_prod_symm _ (hGsub_sq_prod n)
    simp_rw [h_eq]; exact hG_conv
  have h_prod := product_integral_tendsto_of_L2_tendsto
    hf_sq_prod hg_sq_prod hFG_prod hfg_prod hFsub_sq_prod hGsub_sq_prod
    hcross hFg hfG hF_conv_prod hG_conv_prod
  have h_eq_lim : ∫ p, f p.1 p.2 * g p.1 p.2 ∂ν =
      ∫ ω, (∫ s in Icc 0 t, f s ω * g s ω ∂volume) ∂μ :=
    integral_prod_symm _ hfg_prod
  have h_eq_n : ∀ n, ∫ p, F n p.1 p.2 * G n p.1 p.2 ∂ν =
      ∫ ω, (∫ s in Icc 0 t, F n s ω * G n s ω ∂volume) ∂μ :=
    fun n => integral_prod_symm _ (hFG_prod n)
  rw [h_eq_lim] at h_prod
  simp_rw [h_eq_n] at h_prod
  exact h_prod
