/-
Copyright (c) 2025 ModularPhysics. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ModularPhysics Contributors
-/
import StochasticPDE.ItoCalculus.SimpleProcess

/-!
# Common Refinement of Simple Process Partitions

Infrastructure for refining simple process partitions and proving that
refinement preserves the stochastic integral. Also includes merged processes
for the bilinear isometry.

## Main Results

* `SimpleProcess.valueAtTime_jointly_measurable` — Joint measurability in (s, ω)
* `SimpleProcess.valueAtTime_sq_integral_eq_sum` — ∫₀ᵗ val² ds as a finite sum
* `SimpleProcess.stochasticIntegral_at_eq_min` — Min-capped reformulation
* `SimpleProcess.refinement_preserves_integral` — Refinement preserves the integral
* `mergedProcess` — Merged simple process for two simple processes
-/

namespace SPDE

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace SimpleProcess

variable {F : Filtration Ω ℝ}

/-- Collect partition times into a Finset. -/
noncomputable def partitionFinset (H : SimpleProcess F) : Finset ℝ :=
  Finset.image H.times Finset.univ

/-- valueAtTime is jointly measurable in (s, ω).
    Key for Fubini/Tonelli arguments with simple process integrands.
    Proof: express as ∑_j 𝟙_{[t_j,t_{j+1})}(s) · values_j(ω), each term is
    measurable (product of measurable functions of s and ω). -/
theorem valueAtTime_jointly_measurable (H : SimpleProcess F) :
    Measurable (fun p : ℝ × Ω => H.valueAtTime p.1 p.2) := by
  -- Express as a sum of products: 𝟙_{Ico}(s) * values(ω)
  have h_eq : ∀ p : ℝ × Ω, H.valueAtTime p.1 p.2 =
      ∑ j : Fin H.n, if hj : (j : ℕ) + 1 < H.n then
        (Set.Ico (H.times j) (H.times ⟨(j:ℕ) + 1, hj⟩)).indicator
          (fun _ => (1 : ℝ)) p.1 * H.values j p.2
      else 0 := by
    intro ⟨s, ω⟩
    simp only
    unfold valueAtTime
    split
    · next hex =>
      obtain ⟨hj_lt, hs_lo, hs_hi⟩ := hex.choose_spec
      rw [Finset.sum_eq_single hex.choose]
      · -- Chosen term: indicator is 1, so 1 * values = values
        rw [dif_pos hj_lt, Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hs_lo, hs_hi⟩), one_mul]
      · -- Other terms are 0 by disjointness of intervals
        intro k _ hk_ne
        by_cases hk : (k : ℕ) + 1 < H.n
        · rw [dif_pos hk, Set.indicator_of_notMem, zero_mul]
          rw [Set.mem_Ico]; push_neg
          intro hk_lo
          by_contra hk_hi; push_neg at hk_hi
          apply hk_ne; ext
          by_contra h_val_ne
          rcases Nat.lt_or_gt_of_ne h_val_ne with hlt | hgt
          · have : H.times ⟨(k:ℕ)+1, hk⟩ ≤ H.times hex.choose := by
              rcases (Nat.succ_le_of_lt hlt).eq_or_lt with heq | hstrict
              · exact le_of_eq (congrArg H.times (Fin.ext heq))
              · exact le_of_lt (H.increasing ⟨(k:ℕ)+1, hk⟩ hex.choose hstrict)
            linarith
          · have : H.times ⟨(hex.choose:ℕ)+1, hj_lt⟩ ≤ H.times k := by
              rcases (Nat.succ_le_of_lt hgt).eq_or_lt with heq | hstrict
              · exact le_of_eq (congrArg H.times (Fin.ext heq))
              · exact le_of_lt (H.increasing ⟨(hex.choose:ℕ)+1, hj_lt⟩ k hstrict)
            linarith
        · rw [dif_neg hk]
      · exact fun h => absurd (Finset.mem_univ _) h
    · next hnex =>
      push_neg at hnex
      simp only
      symm
      apply Finset.sum_eq_zero; intro j _
      by_cases hj : (j : ℕ) + 1 < H.n
      · rw [dif_pos hj, Set.indicator_of_notMem, zero_mul]
        rw [Set.mem_Ico]; push_neg
        intro hlo; exact hnex j hj hlo
      · rw [dif_neg hj]
  -- Measurability of the sum form
  rw [show (fun p : ℝ × Ω => H.valueAtTime p.1 p.2) = fun p =>
      ∑ j : Fin H.n, if hj : (j : ℕ) + 1 < H.n then
        (Set.Ico (H.times j) (H.times ⟨(j:ℕ) + 1, hj⟩)).indicator
          (fun _ => (1 : ℝ)) p.1 * H.values j p.2
      else 0 from funext h_eq]
  apply Finset.measurable_sum Finset.univ fun j _ => ?_
  by_cases hj : (j : ℕ) + 1 < H.n
  · simp only [dif_pos hj]
    exact ((measurable_const.indicator measurableSet_Ico).comp measurable_fst).mul
      ((H.adapted j).comp measurable_snd)
  · simp only [dif_neg hj]; exact measurable_const

/-- Decomposition of valueAtTime as indicator sum, for a single point (s, ω). -/
theorem valueAtTime_eq_sum_indicator (H : SimpleProcess F) (s : ℝ) (ω : Ω) :
    H.valueAtTime s ω =
    ∑ j : Fin H.n, if hj : (j : ℕ) + 1 < H.n then
      (Set.Ico (H.times j) (H.times ⟨(j:ℕ) + 1, hj⟩)).indicator
        (fun _ => (1 : ℝ)) s * H.values j ω
    else 0 := by
  unfold valueAtTime
  split
  · next hex =>
    obtain ⟨hj_lt, hs_lo, hs_hi⟩ := hex.choose_spec
    rw [Finset.sum_eq_single hex.choose]
    · rw [dif_pos hj_lt, Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hs_lo, hs_hi⟩), one_mul]
    · intro k _ hk_ne
      by_cases hk : (k : ℕ) + 1 < H.n
      · rw [dif_pos hk, Set.indicator_of_notMem, zero_mul]
        rw [Set.mem_Ico]; push_neg
        intro hk_lo
        by_contra hk_hi; push_neg at hk_hi
        apply hk_ne; ext
        by_contra h_val_ne
        rcases Nat.lt_or_gt_of_ne h_val_ne with hlt | hgt
        · have : H.times ⟨(k:ℕ)+1, hk⟩ ≤ H.times hex.choose := by
            rcases (Nat.succ_le_of_lt hlt).eq_or_lt with heq | hstrict
            · exact le_of_eq (congrArg H.times (Fin.ext heq))
            · exact le_of_lt (H.increasing ⟨(k:ℕ)+1, hk⟩ hex.choose hstrict)
          linarith
        · have : H.times ⟨(hex.choose:ℕ)+1, hj_lt⟩ ≤ H.times k := by
            rcases (Nat.succ_le_of_lt hgt).eq_or_lt with heq | hstrict
            · exact le_of_eq (congrArg H.times (Fin.ext heq))
            · exact le_of_lt (H.increasing ⟨(hex.choose:ℕ)+1, hj_lt⟩ k hstrict)
          linarith
      · rw [dif_neg hk]
    · exact fun h => absurd (Finset.mem_univ _) h
  · next hnex =>
    push_neg at hnex
    symm; apply Finset.sum_eq_zero; intro j _
    by_cases hj : (j : ℕ) + 1 < H.n
    · rw [dif_pos hj, Set.indicator_of_notMem, zero_mul]
      rw [Set.mem_Ico]; push_neg
      intro hlo; exact hnex j hj hlo
    · rw [dif_neg hj]

/-- The integral of valueAtTime² on [0,t] equals a sum over partition intervals.
    Key for connecting the Itô isometry (LHS = sum) to the integral form (RHS). -/
theorem valueAtTime_sq_integral_eq_sum (H : SimpleProcess F)
    (hnn : ∀ i : Fin H.n, 0 ≤ H.times i)
    (t : ℝ) (_ht : 0 ≤ t) (ω : Ω) :
    ∫ s in Set.Icc 0 t, (H.valueAtTime s ω) ^ 2 ∂volume =
    ∑ i : Fin H.n, if h : (i : ℕ) + 1 < H.n then
      (H.values i ω) ^ 2 * (min (H.times ⟨i + 1, h⟩) t - min (H.times i) t)
    else 0 := by
  -- Step 1: Express val²(s,ω) as a sum of indicator functions
  -- val²(s,ω) = ∑_j dite(j+1<n, indicator(Ico, fun _ => v_j²)(s), 0)
  -- This uses disjointness of the partition intervals.
  have h_sq_eq : ∀ s, (H.valueAtTime s ω) ^ 2 =
      ∑ j : Fin H.n, if hj : (j : ℕ) + 1 < H.n then
        (Set.Ico (H.times j) (H.times ⟨(j:ℕ) + 1, hj⟩)).indicator
          (fun _ => (H.values j ω) ^ 2) s
      else 0 := by
    intro s; unfold valueAtTime
    split
    · next hex =>
      obtain ⟨hj_lt, hs_lo, hs_hi⟩ := hex.choose_spec
      rw [Finset.sum_eq_single hex.choose]
      · rw [dif_pos hj_lt, Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hs_lo, hs_hi⟩)]
      · intro k _ hk_ne
        by_cases hk : (k : ℕ) + 1 < H.n
        · rw [dif_pos hk, Set.indicator_of_notMem]
          rw [Set.mem_Ico]; push_neg; intro hk_lo
          by_contra hk_hi; push_neg at hk_hi
          apply hk_ne; ext; by_contra h_val_ne
          rcases Nat.lt_or_gt_of_ne h_val_ne with hlt | hgt
          · have : H.times ⟨(k:ℕ)+1, hk⟩ ≤ H.times hex.choose := by
              rcases (Nat.succ_le_of_lt hlt).eq_or_lt with heq | hstrict
              · exact le_of_eq (congrArg H.times (Fin.ext heq))
              · exact le_of_lt (H.increasing ⟨(k:ℕ)+1, hk⟩ hex.choose hstrict)
            linarith
          · have : H.times ⟨(hex.choose:ℕ)+1, hj_lt⟩ ≤ H.times k := by
              rcases (Nat.succ_le_of_lt hgt).eq_or_lt with heq | hstrict
              · exact le_of_eq (congrArg H.times (Fin.ext heq))
              · exact le_of_lt (H.increasing ⟨(hex.choose:ℕ)+1, hj_lt⟩ k hstrict)
            linarith
        · rw [dif_neg hk]
      · exact fun h => absurd (Finset.mem_univ _) h
    · next hnex =>
      push_neg at hnex
      simp only [sq, mul_zero]
      symm; apply Finset.sum_eq_zero; intro j _
      by_cases hj : (j : ℕ) + 1 < H.n
      · rw [dif_pos hj, Set.indicator_of_notMem]
        rw [Set.mem_Ico]; push_neg; intro hlo; exact hnex j hj hlo
      · rw [dif_neg hj]
  -- Step 2: Integrate the sum form term by term
  haveI h_fin_vol : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  simp_rw [h_sq_eq]
  rw [MeasureTheory.integral_finset_sum]
  · -- Show each integrated term equals the target
    congr 1; ext i
    by_cases hi : (i : ℕ) + 1 < H.n
    · simp only [dif_pos hi]
      -- ∫ s in Icc 0 t, indicator(Ico, fun _ => c)(s) ∂vol
      -- = ∫ s in (Icc 0 t ∩ Ico), c ∂vol   (by setIntegral_indicator)
      -- = c * vol(Icc 0 t ∩ Ico).toReal     (by setIntegral_const)
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ico,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      -- Compute volume(Icc 0 t ∩ Ico t_j t_{j+1})
      congr 1
      set tj := H.times i
      set tj1 := H.times ⟨(i:ℕ) + 1, hi⟩
      have htj_lt : tj < tj1 := H.increasing i ⟨(i:ℕ)+1, hi⟩ (by simp [Fin.lt_def])
      have htj_nn := hnn i
      by_cases hle : tj ≤ t
      · rw [min_eq_left hle]
        by_cases hle2 : tj1 ≤ t
        · rw [min_eq_left hle2]
          have h_inter : Set.Icc 0 t ∩ Set.Ico tj tj1 = Set.Ico tj tj1 := by
            ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
            exact ⟨fun ⟨_, h2⟩ => h2,
              fun ⟨h1, h2⟩ => ⟨⟨le_trans htj_nn h1, le_trans (le_of_lt h2) hle2⟩, h1, h2⟩⟩
          rw [h_inter, Real.volume_real_Ico_of_le (by linarith)]
        · push_neg at hle2
          rw [min_eq_right (le_of_lt hle2)]
          have h_inter : Set.Icc 0 t ∩ Set.Ico tj tj1 = Set.Icc tj t := by
            ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
            exact ⟨fun ⟨⟨_, hst⟩, hsj, _⟩ => ⟨hsj, hst⟩,
              fun ⟨hsj, hst⟩ => ⟨⟨le_trans htj_nn hsj, hst⟩, hsj, lt_of_le_of_lt hst hle2⟩⟩
          rw [h_inter, Real.volume_real_Icc_of_le (by linarith)]
      · push_neg at hle
        rw [min_eq_right (le_of_lt hle),
            min_eq_right (le_trans (le_of_lt hle) (le_of_lt htj_lt))]
        have h_inter : Set.Icc 0 t ∩ Set.Ico tj tj1 = ∅ := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, Set.mem_empty_iff_false,
            iff_false, not_and, not_lt]
          exact fun ⟨_, hst⟩ hsj =>
            absurd (lt_of_le_of_lt hst (lt_of_lt_of_le hle hsj)) (lt_irrefl _)
        rw [h_inter]; simp
    · simp only [dif_neg hi]; simp
  · -- Integrability of each term
    intro j _
    by_cases hj : (j : ℕ) + 1 < H.n
    · simp only [dif_pos hj]
      exact (integrable_const ((H.values j ω) ^ 2)).indicator measurableSet_Ico
    · simp only [dif_neg hj]; exact integrable_zero _ _ _

/-! ## Min-capped reformulation of stochastic integral -/

/-- Key observation: when t_i > t, the summand in stochasticIntegral_at is 0,
    which equals v_i * (W(min(t_{i+1},t)) - W(min(t_i,t))) since both mins equal t.
    This allows a uniform formula using min. -/
theorem stochasticIntegral_at_eq_min (H : SimpleProcess F) (W : BrownianMotion Ω μ)
    (t : ℝ) (ω : Ω) :
    H.stochasticIntegral_at W t ω =
    ∑ i : Fin H.n, if h : (i : ℕ) + 1 < H.n then
      H.values i ω * (W.process (min (H.times ⟨i + 1, h⟩) t) ω -
                       W.process (min (H.times i) t) ω)
    else 0 := by
  unfold stochasticIntegral_at
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (i : ℕ) + 1 < H.n
  · simp only [dif_pos h]
    by_cases h_full : H.times ⟨(i : ℕ) + 1, h⟩ ≤ t
    · -- Full interval: min(t_{i+1}, t) = t_{i+1}
      simp only [if_pos h_full, min_eq_left h_full,
        min_eq_left (le_trans (le_of_lt (H.increasing i ⟨(i : ℕ) + 1, h⟩
          (by simp [Fin.lt_def]))) h_full)]
    · push_neg at h_full
      by_cases h_start : H.times i ≤ t
      · -- Partial interval: min(t_{i+1}, t) = t, min(t_i, t) = t_i
        simp only [if_neg (not_le.mpr h_full), if_pos h_start,
          min_eq_right (le_of_lt h_full), min_eq_left h_start]
      · -- Past the interval: both mins = t, difference = 0
        push_neg at h_start
        simp only [if_neg (not_le.mpr h_full), if_neg (not_le.mpr h_start),
          min_eq_right (le_of_lt h_full), min_eq_right (le_of_lt h_start),
          sub_self, mul_zero]
  · simp only [dif_neg h]

/-! ## Telescoping for min-capped sums

The key property: for a ≤ b ≤ c, W(min(c,t)) - W(min(a,t))
= (W(min(b,t)) - W(min(a,t))) + (W(min(c,t)) - W(min(b,t))).
This is just algebra (sub_add_sub_cancel). -/

/-- The stochastic integral only depends on the step function values.
    If two processes have the same partition and the same values on active intervals
    (i.e., same values at index i for all i with i+1 < n), then they have the
    same stochasticIntegral_at. -/
theorem stochasticIntegral_at_eq_of_same_active_values
    (H₁ H₂ : SimpleProcess F) (W : BrownianMotion Ω μ) (t : ℝ) (ω : Ω)
    (hn : H₁.n = H₂.n)
    (ht : ∀ i : Fin H₁.n, H₁.times i = H₂.times (Fin.cast hn i))
    (hv : ∀ (i : Fin H₁.n) (_ : (i : ℕ) + 1 < H₁.n),
      H₁.values i ω = H₂.values (Fin.cast hn i) ω) :
    H₁.stochasticIntegral_at W t ω = H₂.stochasticIntegral_at W t ω := by
  unfold stochasticIntegral_at
  refine Fintype.sum_equiv (Fin.castOrderIso hn).toEquiv _ _ fun i => ?_
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
  by_cases h : (i : ℕ) + 1 < H₁.n
  · have h' : (Fin.cast hn i : ℕ) + 1 < H₂.n := by
      change (i : ℕ) + 1 < H₂.n; omega
    simp only [dif_pos h, dif_pos h']
    rw [ht i, ht ⟨(i : ℕ) + 1, h⟩, hv i h]
    simp [Fin.cast]
  · have h' : ¬((Fin.cast hn i : ℕ) + 1 < H₂.n) := by
      change ¬((i : ℕ) + 1 < H₂.n); omega
    simp only [dif_neg h, dif_neg h']

/-! ## The merged partition construction

Given SimpleProcesses H₁ and H₂, we construct a SimpleProcess on the
union of their partition times whose integral equals the linear combination
of their integrals. -/

section MergedPartition

variable (H₁ H₂ : SimpleProcess F) (a b : ℝ)

/-- The union of partition times. -/
noncomputable def mergedFinset (H₁ H₂ : SimpleProcess F) : Finset ℝ :=
  H₁.partitionFinset ∪ H₂.partitionFinset

/-- The sorted merged times as a list. -/
noncomputable def mergedList (H₁ H₂ : SimpleProcess F) : List ℝ :=
  (mergedFinset H₁ H₂).sort (· ≤ ·)

/-- Number of merged partition times. -/
noncomputable def mergedLen (H₁ H₂ : SimpleProcess F) : ℕ :=
  (mergedFinset H₁ H₂).card

theorem mergedList_length :
    (mergedList H₁ H₂).length = mergedLen H₁ H₂ := by
  simp [mergedList, mergedLen, Finset.length_sort]

/-- The merged times are strictly sorted. -/
theorem mergedList_sortedLT :
    (mergedList H₁ H₂).SortedLT :=
  Finset.sortedLT_sort _

/-- Strict monotonicity of merged times. -/
theorem mergedList_strictMono :
    StrictMono (mergedList H₁ H₂).get :=
  (mergedList_sortedLT H₁ H₂).strictMono_get

/-- H₁'s times are in the merged finset. -/
theorem times_mem_merged₁ (i : Fin H₁.n) :
    H₁.times i ∈ mergedFinset H₁ H₂ :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- H₂'s times are in the merged finset. -/
theorem times_mem_merged₂ (j : Fin H₂.n) :
    H₂.times j ∈ mergedFinset H₁ H₂ :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

end MergedPartition

/-! ## The merged SimpleProcess -/

/-- Construct the merged SimpleProcess for linear combination.
    Uses the sorted union of partition times, with values determined
    by valueAtTime lookups on the original processes. -/
noncomputable def mergedProcess (H₁ H₂ : SimpleProcess F) (a b : ℝ) : SimpleProcess F where
  n := mergedLen H₁ H₂
  times := fun k =>
    (mergedList H₁ H₂).get (k.cast (mergedList_length H₁ H₂).symm)
  values := fun k ω =>
    let s := (mergedList H₁ H₂).get (k.cast (mergedList_length H₁ H₂).symm)
    a * H₁.valueAtTime s ω + b * H₂.valueAtTime s ω
  increasing := by
    intro i j hij
    exact mergedList_strictMono H₁ H₂ (by
      simp only [Fin.lt_def] at hij ⊢
      exact hij)
  adapted := by
    intro i
    exact (measurable_const.mul (measurable_valueAtTime H₁ _)).add
      (measurable_const.mul (measurable_valueAtTime H₂ _))

/-! ## Integral equality for the merged process

The main technical result: the integral of the merged process equals
the linear combination of the original integrals.

The proof strategy:
1. Rewrite all integrals using the min formulation
2. Distribute the linear combination through the merged sum
3. Show each "H₁ part" sum equals H₁'s integral (refinement preserves integral)
4. Similarly for H₂

Step 3 is the key "refinement preserves integral" result, proved via
induction on extra time points. -/

/-- Key property of valueAtTime: if s is in interval [t_j, t_{j+1}),
    then valueAtTime returns H.values j. -/
theorem valueAtTime_in_interval (H : SimpleProcess F) {j : Fin H.n}
    (hj : (j : ℕ) + 1 < H.n) {s : ℝ}
    (hs_lo : H.times j ≤ s) (hs_hi : s < H.times ⟨(j : ℕ) + 1, hj⟩) :
    H.valueAtTime s = H.values j := by
  unfold valueAtTime
  have hexists : ∃ (j' : Fin H.n) (_ : (j' : ℕ) + 1 < H.n),
      H.times j' ≤ s ∧ s < H.times ⟨(j' : ℕ) + 1, ‹_›⟩ :=
    ⟨j, hj, hs_lo, hs_hi⟩
  rw [dif_pos hexists]
  -- The chosen index must equal j (intervals are disjoint for strictly increasing times)
  obtain ⟨hj', hs'_lo, hs'_hi⟩ := hexists.choose_spec
  -- Need to show H.values hexists.choose = H.values j
  congr 1
  by_contra h_ne
  rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
  · -- hexists.choose < j: t_{choose+1} ≤ t_j ≤ s, contradicting s < t_{choose+1}
    have h_nat : (hexists.choose : ℕ) < (j : ℕ) := h_lt
    have h_succ_le : (hexists.choose : ℕ) + 1 ≤ (j : ℕ) := Nat.succ_le_of_lt h_nat
    have h_le : H.times ⟨(hexists.choose : ℕ) + 1, hj'⟩ ≤ H.times j := by
      rcases h_succ_le.eq_or_lt with h_eq | h_strict
      · exact le_of_eq (congrArg H.times (Fin.ext h_eq))
      · exact le_of_lt (H.increasing ⟨(hexists.choose : ℕ) + 1, hj'⟩ j
            (show (⟨_, hj'⟩ : Fin H.n) < j from h_strict))
    linarith
  · -- hexists.choose > j: t_{j+1} ≤ t_choose ≤ s, contradicting s < t_{j+1}
    have h_nat : (j : ℕ) < (hexists.choose : ℕ) := h_gt
    have h_succ_le : (j : ℕ) + 1 ≤ (hexists.choose : ℕ) := Nat.succ_le_of_lt h_nat
    have h_le : H.times ⟨(j : ℕ) + 1, hj⟩ ≤ H.times hexists.choose := by
      rcases h_succ_le.eq_or_lt with h_eq | h_strict
      · exact le_of_eq (congrArg H.times (Fin.ext h_eq))
      · exact le_of_lt (H.increasing ⟨(j : ℕ) + 1, hj⟩ hexists.choose
            (show (⟨_, hj⟩ : Fin H.n) < hexists.choose from h_strict))
    linarith

/-- valueAtTime returns 0 when s is before all partition times. -/
theorem valueAtTime_before (H : SimpleProcess F) {s : ℝ}
    (hn : H.n > 0)
    (hs : s < H.times ⟨0, hn⟩) :
    H.valueAtTime s = fun _ => 0 := by
  unfold valueAtTime
  rw [dif_neg]
  push_neg
  intro j hj hs_lo
  exfalso
  have h0 : H.times ⟨0, hn⟩ ≤ H.times j := by
    by_cases h : (j : ℕ) = 0
    · have : j = ⟨0, hn⟩ := Fin.ext h; rw [this]
    · exact le_of_lt (H.increasing ⟨0, hn⟩ j (by simp [Fin.lt_def]; omega))
  linarith

/-- valueAtTime returns 0 when s is past the last active interval. -/
theorem valueAtTime_after (H : SimpleProcess F) {s : ℝ}
    (hn : H.n ≥ 1)
    (hs : H.times ⟨H.n - 1, by omega⟩ ≤ s) :
    H.valueAtTime s = fun _ => 0 := by
  unfold valueAtTime
  rw [dif_neg]
  push_neg
  intro j hj hs_lo
  -- Goal: H.times ⟨j+1, hj⟩ ≤ s
  -- j+1 < n means j+1 ≤ n-1, so t_{j+1} ≤ t_{n-1} ≤ s
  calc H.times ⟨(j : ℕ) + 1, hj⟩
      ≤ H.times ⟨H.n - 1, by omega⟩ := by
        by_cases h : (j : ℕ) + 1 = H.n - 1
        · have : (⟨(j : ℕ) + 1, hj⟩ : Fin H.n) = ⟨H.n - 1, by omega⟩ := Fin.ext (by omega)
          rw [this]
        · exact le_of_lt (H.increasing ⟨(j : ℕ) + 1, hj⟩ ⟨H.n - 1, by omega⟩
            (by simp [Fin.lt_def]; omega))
    _ ≤ s := hs

/-! ## valueAtTime constancy between partition times -/

/-- If no partition time lies in the half-open interval (s₁, s₂], then
    valueAtTime is the same at s₁ and s₂. This is the key ingredient
    for the telescoping argument: inserting/removing a non-partition point
    doesn't change the step-function value. -/
theorem valueAtTime_eq_no_partition_in_Ioc (H : SimpleProcess F) {s₁ s₂ : ℝ}
    (h_lt : s₁ < s₂)
    (h_no_in : ∀ i : Fin H.n, ¬(s₁ < H.times i ∧ H.times i ≤ s₂)) :
    H.valueAtTime s₁ = H.valueAtTime s₂ := by
  -- Case split: is s₁ in some interval [t_j, t_{j+1})?
  by_cases hs₁ : ∃ (j : Fin H.n) (_ : (j : ℕ) + 1 < H.n),
      H.times j ≤ s₁ ∧ s₁ < H.times ⟨(j : ℕ) + 1, ‹_›⟩
  · -- s₁ ∈ [t_j, t_{j+1}). Both s₁ and s₂ are in interval j.
    obtain ⟨j, hj, hj_lo, hj_hi⟩ := hs₁
    have hs₂_hi : s₂ < H.times ⟨(j : ℕ) + 1, hj⟩ := by
      by_contra h; push_neg at h
      exact h_no_in ⟨(j : ℕ) + 1, hj⟩ ⟨by linarith, h⟩
    rw [valueAtTime_in_interval H hj hj_lo hj_hi,
        valueAtTime_in_interval H hj (le_trans hj_lo (le_of_lt h_lt)) hs₂_hi]
  · -- s₁ not in any interval. Show s₂ is also not in any interval.
    unfold valueAtTime
    rw [dif_neg hs₁]
    suffices hs₂ : ¬∃ (j : Fin H.n) (_ : (j : ℕ) + 1 < H.n),
        H.times j ≤ s₂ ∧ s₂ < H.times ⟨(j : ℕ) + 1, ‹_›⟩ by
      rw [dif_neg hs₂]
    intro ⟨j, hj, hj_lo, hj_hi⟩
    by_cases h_le : H.times j ≤ s₁
    · exact hs₁ ⟨j, hj, h_le, lt_trans h_lt hj_hi⟩
    · push_neg at h_le
      exact h_no_in j ⟨h_le, hj_lo⟩

/-! ## Partition infrastructure for refinement proof -/

/-- H.times is strictly monotone. -/
theorem times_strictMono (H : SimpleProcess F) : StrictMono H.times := H.increasing

/-- H.times is injective. -/
theorem times_injective (H : SimpleProcess F) : Function.Injective H.times :=
  H.times_strictMono.injective

/-- The partition finset has cardinality H.n. -/
theorem partitionFinset_card (H : SimpleProcess F) :
    H.partitionFinset.card = H.n := by
  unfold partitionFinset
  rw [Finset.card_image_of_injective _ H.times_injective, Finset.card_univ, Fintype.card_fin]

/-- valueAtTime at a partition time t_j equals H.values j (when j+1 < n). -/
theorem valueAtTime_partition_time (H : SimpleProcess F) (j : Fin H.n)
    (hj : (j : ℕ) + 1 < H.n) :
    H.valueAtTime (H.times j) = H.values j :=
  H.valueAtTime_in_interval hj le_rfl
    (H.increasing j ⟨(j : ℕ) + 1, hj⟩ (by simp [Fin.lt_def]))

/-- The sorted partition finset equals List.ofFn H.times. -/
theorem sort_partitionFinset_eq (H : SimpleProcess F) :
    H.partitionFinset.sort (· ≤ ·) = List.ofFn H.times := by
  have h_pw₁ : (H.partitionFinset.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort H.partitionFinset (· ≤ ·)
  have h_sorted₁ : (H.partitionFinset.sort (· ≤ ·)).SortedLE := h_pw₁.sortedLE
  have h_sorted₂ : (List.ofFn H.times).SortedLE :=
    (List.pairwise_ofFn.mpr (fun (i j : Fin H.n) (hij : i < j) =>
      le_of_lt (H.increasing i j hij))).sortedLE
  have h_perm : List.Perm (H.partitionFinset.sort (· ≤ ·)) (List.ofFn H.times) := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (List.nodup_ofFn.mpr H.times_injective)]
    intro x
    simp only [Finset.mem_sort, partitionFinset, Finset.mem_image, Finset.mem_univ, true_and,
      List.mem_ofFn', Set.mem_range]
  exact List.Perm.eq_of_sortedLE h_sorted₁ h_sorted₂ h_perm

/-- The refined sum of a simple process over a sorted list of time points.
    This packages the common sum expression used in refinement arguments. -/
structure IntegratorProcess (Ω : Type*) where
  process : ℝ → Ω → ℝ

/-- Forget the probabilistic laws and retain only the Brownian sample process. -/
abbrev brownianIntegratorProcess (W : BrownianMotion Ω μ) :
    IntegratorProcess Ω :=
  ⟨W.process⟩

/-- The min-capped integral of a simple process against an arbitrary
integrator process. -/
noncomputable def integralAgainst (H : SimpleProcess F) (Y : IntegratorProcess Ω)
    (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin H.n, if h : (i : ℕ) + 1 < H.n then
    H.values i ω *
      (Y.process (min (H.times ⟨i + 1, h⟩) t) ω -
       Y.process (min (H.times i) t) ω)
  else 0

/-- Brownian simple integration is the generic min-capped integral against
the Brownian sample process. -/
theorem stochasticIntegral_at_eq_integralAgainst
    (H : SimpleProcess F) (W : BrownianMotion Ω μ) (t : ℝ) (ω : Ω) :
    H.stochasticIntegral_at W t ω =
      H.integralAgainst (brownianIntegratorProcess W) t ω :=
  H.stochasticIntegral_at_eq_min W t ω

/-- The refined sum of a simple process against an arbitrary integrator. -/
noncomputable def refinedSum (H : SimpleProcess F) (Y : IntegratorProcess Ω)
    (t : ℝ) (ω : Ω) (L : List ℝ) : ℝ :=
  ∑ k : Fin L.length, if hk : (k : ℕ) + 1 < L.length then
    H.valueAtTime (L.get k) ω *
      (Y.process (min (L.get ⟨(k : ℕ) + 1, hk⟩) t) ω -
       Y.process (min (L.get k) t) ω)
  else 0

/-- Across two adjacent points of a refinement, the refined integral changes
by exactly the corresponding single summand. -/
theorem refinedSum_increment_adjacent
    (H : SimpleProcess F) (Y : IntegratorProcess Ω)
    (L : List ℝ) (hL : L.SortedLT)
    (k : ℕ) (hk : k + 1 < L.length) (t : ℝ) (ω : Ω) :
    H.refinedSum Y (min L[k + 1] t) ω L -
        H.refinedSum Y (min L[k] t) ω L =
      H.valueAtTime L[k] ω *
        (Y.process (min L[k + 1] t) ω -
         Y.process (min L[k] t) ω) := by
  unfold refinedSum
  rw [← Finset.sum_sub_distrib]
  calc
    ∑ j : Fin L.length,
        ((if hj : (j : ℕ) + 1 < L.length then
            H.valueAtTime (L.get j) ω *
              (Y.process
                  (min (L.get ⟨(j : ℕ) + 1, hj⟩) (min L[k + 1] t)) ω -
               Y.process (min (L.get j) (min L[k + 1] t)) ω)
          else 0) -
        (if hj : (j : ℕ) + 1 < L.length then
            H.valueAtTime (L.get j) ω *
              (Y.process
                  (min (L.get ⟨(j : ℕ) + 1, hj⟩) (min L[k] t)) ω -
               Y.process (min (L.get j) (min L[k] t)) ω)
          else 0)) =
      ∑ j : Fin L.length, if (j : ℕ) = k then
        H.valueAtTime L[k] ω *
          (Y.process (min L[k + 1] t) ω -
           Y.process (min L[k] t) ω)
        else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : (j : ℕ) + 1 < L.length
      · simp only [dif_pos hj]
        rcases lt_trichotomy (j : ℕ) k with hjk | hjk | hkj
        · have hj1k : (j : ℕ) + 1 ≤ k := Nat.succ_le_of_lt hjk
          have h_j1_k : L.get ⟨(j : ℕ) + 1, hj⟩ ≤ L[k] :=
            hL.strictMono_get.monotone (show
              (⟨(j : ℕ) + 1, hj⟩ : Fin L.length) ≤ ⟨k, by omega⟩ from hj1k)
          have h_j_k : L.get j ≤ L[k] :=
            hL.strictMono_get.monotone (show
              j ≤ (⟨k, by omega⟩ : Fin L.length) from Nat.le_of_lt hjk)
          have hkk1 : L[k] ≤ L[k + 1] :=
            le_of_lt (hL.strictMono_get (show
              (⟨k, by omega⟩ : Fin L.length) <
                ⟨k + 1, by omega⟩ by simp [Fin.lt_def]))
          have h_j1_k1 : L.get ⟨(j : ℕ) + 1, hj⟩ ≤ L[k + 1] :=
            h_j1_k.trans hkk1
          have h_j_k1 : L.get j ≤ L[k + 1] := h_j_k.trans hkk1
          have e_j1_k1 :
              min (L.get ⟨(j : ℕ) + 1, hj⟩) (min L[k + 1] t) =
                min (L.get ⟨(j : ℕ) + 1, hj⟩) t := by
            rw [← min_assoc, min_eq_left h_j1_k1]
          have e_j_k1 :
              min (L.get j) (min L[k + 1] t) = min (L.get j) t := by
            rw [← min_assoc, min_eq_left h_j_k1]
          have e_j1_k :
              min (L.get ⟨(j : ℕ) + 1, hj⟩) (min L[k] t) =
                min (L.get ⟨(j : ℕ) + 1, hj⟩) t := by
            rw [← min_assoc, min_eq_left h_j1_k]
          have e_j_k :
              min (L.get j) (min L[k] t) = min (L.get j) t := by
            rw [← min_assoc, min_eq_left h_j_k]
          simp only [if_neg (ne_of_lt hjk)]
          rw [e_j1_k1, e_j_k1, e_j1_k, e_j_k]
          ring
        · subst k
          have hjj1 : L[(j : ℕ)] ≤ L[(j : ℕ) + 1] :=
            le_of_lt (hL.strictMono_get (show
              j < (⟨(j : ℕ) + 1, hj⟩ : Fin L.length) by simp [Fin.lt_def]))
          have e_left :
              min L[(j : ℕ)] (min L[(j : ℕ) + 1] t) =
                min L[(j : ℕ)] t := by
            rw [← min_assoc, min_eq_left hjj1]
          have e_right :
              min L[(j : ℕ) + 1] (min L[(j : ℕ)] t) =
                min L[(j : ℕ)] t :=
            min_eq_right (min_le_left _ _ |>.trans hjj1)
          have e_top :
              min L[(j : ℕ) + 1] (min L[(j : ℕ) + 1] t) =
                min L[(j : ℕ) + 1] t := by
            rw [← min_assoc, min_self]
          have e_bottom :
              min L[(j : ℕ)] (min L[(j : ℕ)] t) =
                min L[(j : ℕ)] t := by
            rw [← min_assoc, min_self]
          simp only [List.get_eq_getElem]
          rw [e_left, e_right, e_top, e_bottom]
          simp only [if_pos]
          ring
        · have hk1j : k + 1 ≤ (j : ℕ) := Nat.succ_le_of_lt hkj
          have h_k1_j : L[k + 1] ≤ L.get j :=
            hL.strictMono_get.monotone (show
              (⟨k + 1, by omega⟩ : Fin L.length) ≤ j from hk1j)
          have h_k_j : L[k] ≤ L.get j :=
            le_trans
              (le_of_lt (hL.strictMono_get (show
                (⟨k, by omega⟩ : Fin L.length) <
                  ⟨k + 1, by omega⟩ by simp [Fin.lt_def])))
              h_k1_j
          have h_k1_j1 : L[k + 1] ≤ L.get ⟨(j : ℕ) + 1, hj⟩ :=
            le_trans h_k1_j (le_of_lt (hL.strictMono_get (show
              j < (⟨(j : ℕ) + 1, hj⟩ : Fin L.length) by simp [Fin.lt_def])))
          have h_k_j1 : L[k] ≤ L.get ⟨(j : ℕ) + 1, hj⟩ :=
            le_trans h_k_j (le_of_lt (hL.strictMono_get (show
              j < (⟨(j : ℕ) + 1, hj⟩ : Fin L.length) by simp [Fin.lt_def])))
          have e_j1_k1 :
              min (L.get ⟨(j : ℕ) + 1, hj⟩) (min L[k + 1] t) =
                min L[k + 1] t :=
            min_eq_right ((min_le_left _ _).trans h_k1_j1)
          have e_j_k1 :
              min (L.get j) (min L[k + 1] t) = min L[k + 1] t :=
            min_eq_right ((min_le_left _ _).trans h_k1_j)
          have e_j1_k :
              min (L.get ⟨(j : ℕ) + 1, hj⟩) (min L[k] t) =
                min L[k] t :=
            min_eq_right ((min_le_left _ _).trans h_k_j1)
          have e_j_k :
              min (L.get j) (min L[k] t) = min L[k] t :=
            min_eq_right ((min_le_left _ _).trans h_k_j)
          simp only [if_neg (ne_of_gt hkj)]
          rw [e_j1_k1, e_j_k1, e_j1_k, e_j_k]
          ring
      · simp only [dif_neg hj]
        have hj_ne : (j : ℕ) ≠ k := by
          intro h
          subst h
          exact hj hk
        simp [hj_ne]
    _ = H.valueAtTime L[k] ω *
          (Y.process (min L[k + 1] t) ω -
           Y.process (min L[k] t) ω) := by
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin L.length)]
      · simp
      · intro b _ hb
        have hbval : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
        simp [hbval]
      · simp

/-- Removing an element from a Finset.sort corresponds to List.erase. -/
theorem sort_erase_comm (S : Finset ℝ) (s : ℝ) (_hs : s ∈ S) :
    (S.erase s).sort (· ≤ ·) = (S.sort (· ≤ ·)).erase s := by
  have h_sorted₁ : ((S.erase s).sort (· ≤ ·)).SortedLE :=
    (Finset.pairwise_sort (S.erase s) (· ≤ ·)).sortedLE
  have h_sorted₂ : ((S.sort (· ≤ ·)).erase s).SortedLE :=
    ((Finset.pairwise_sort S (· ≤ ·)).sublist List.erase_sublist).sortedLE
  have h_nodup_S : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have h_perm : List.Perm ((S.erase s).sort (· ≤ ·)) ((S.sort (· ≤ ·)).erase s) := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (h_nodup_S.erase s)]
    intro x
    simp only [Finset.mem_sort, Finset.mem_erase, h_nodup_S.mem_erase_iff]
  exact List.Perm.eq_of_sortedLE h_sorted₁ h_sorted₂ h_perm

/-! ## Element access in the sorted partition list -/

/-- Accessing elements of a list via a list equality. -/
private theorem getElem_of_eq {L₁ L₂ : List ℝ} (heq : L₁ = L₂)
    (k : ℕ) (hk₁ : k < L₁.length) :
    L₁[k] = L₂[k]'(heq ▸ hk₁) := by subst heq; rfl

/-- Element access in the sorted partition list: the k-th element is H.times k. -/
theorem sort_partitionFinset_getElem (H : SimpleProcess F)
    (k : ℕ) (hk : k < (H.partitionFinset.sort (· ≤ ·)).length) :
    (H.partitionFinset.sort (· ≤ ·))[k] =
    H.times ⟨k, by rw [← H.partitionFinset_card, ← Finset.length_sort (· ≤ ·)]; exact hk⟩ := by
  rw [getElem_of_eq H.sort_partitionFinset_eq k hk]
  simp [List.getElem_ofFn]

/-- Get-based element access for the sorted partition list. -/
theorem sort_partitionFinset_get (H : SimpleProcess F)
    (k : Fin (H.partitionFinset.sort (· ≤ ·)).length) :
    (H.partitionFinset.sort (· ≤ ·)).get k =
    H.times ⟨k.val, by rw [← H.partitionFinset_card, ← Finset.length_sort (· ≤ ·)]; exact k.isLt⟩ := by
  simp only [List.get_eq_getElem]
  exact sort_partitionFinset_getElem H k.val k.isLt

/-! ## Base case: refinedSum over partition finset equals the integral -/

/-- Base case for refinement: the generic integral equals the refined sum over
the original partition. -/
theorem refinedSum_partition_base (H : SimpleProcess F) (Y : IntegratorProcess Ω)
    (t : ℝ) (ω : Ω) :
    H.integralAgainst Y t ω =
    H.refinedSum Y t ω (H.partitionFinset.sort (· ≤ ·)) := by
  unfold integralAgainst
  unfold refinedSum
  set L := H.partitionFinset.sort (· ≤ ·) with hL_def
  have hlen : L.length = H.n := by
    simp [hL_def, H.sort_partitionFinset_eq, List.length_ofFn]
  symm
  exact Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun k => by
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
    by_cases hk : (k : ℕ) + 1 < L.length
    · have hk' : (Fin.cast hlen k : ℕ) + 1 < H.n := by simp [Fin.cast]; omega
      simp only [dif_pos hk, dif_pos hk']
      have hget_k : L.get k = H.times (Fin.cast hlen k) := by
        rw [sort_partitionFinset_get]; congr 1
      have hget_k1 : L.get ⟨(k : ℕ) + 1, hk⟩ =
          H.times ⟨(Fin.cast hlen k : ℕ) + 1, hk'⟩ := by
        rw [sort_partitionFinset_get]; congr 1
      rw [hget_k, hget_k1, valueAtTime_partition_time H (Fin.cast hlen k) hk']
    · have hk' : ¬((Fin.cast hlen k : ℕ) + 1 < H.n) := by simp [Fin.cast]; omega
      simp only [dif_neg hk, dif_neg hk']

/-! ## Telescoping step: removing a non-partition point preserves refinedSum -/

/-- No element of a strictly sorted list lies strictly between consecutive elements. -/
private theorem no_elem_between_sorted {L : List ℝ} (hL : L.SortedLT)
    {p : ℕ} (hp : p + 1 < L.length) {x : ℝ} (hx : x ∈ L)
    (h1 : L[p]'(by omega) < x) (h2 : x < L[p + 1]'hp) : False := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  have hsm := hL.strictMono_get
  have h_pq : p < q := by
    by_contra h; push_neg at h
    have : L[q]'hq ≤ L[p]'(by omega) :=
      hsm.monotone (show (⟨q, hq⟩ : Fin L.length) ≤ ⟨p, by omega⟩ from h)
    linarith
  have h_qp1 : q < p + 1 := by
    by_contra h; push_neg at h
    have : L[p + 1]'hp ≤ L[q]'hq :=
      hsm.monotone (show (⟨p + 1, hp⟩ : Fin L.length) ≤ ⟨q, hq⟩ from h)
    linarith
  omega

/-- In a strictly sorted list containing all partition times, if L[p] is not a
    partition time and p > 0, then `valueAtTime(L[p-1]) = valueAtTime(L[p])`. -/
private theorem valueAtTime_eq_at_nonpartition (H : SimpleProcess F)
    {L : List ℝ} (hL : L.SortedLT) {p : ℕ} (hp : p < L.length) (hp_pos : 0 < p)
    (hs_not : L[p] ∉ H.partitionFinset)
    (hS : ∀ i : Fin H.n, H.times i ∈ L) :
    H.valueAtTime (L[p - 1]'(by omega)) = H.valueAtTime (L[p]) := by
  have hp1 : p - 1 + 1 = p := by omega
  apply valueAtTime_eq_no_partition_in_Ioc H
  · have : (⟨p - 1, by omega⟩ : Fin L.length) < ⟨p, hp⟩ := by simp [Fin.lt_def]; omega
    exact hL.strictMono_get this
  · intro i ⟨h_gt, h_le⟩
    -- h_gt : L[p-1] < H.times i, h_le : H.times i ≤ L[p]
    rcases h_le.lt_or_eq with h_lt | h_eq
    · -- L[p-1] < H.times i < L[p]: impossible
      have hp1_lt : p - 1 + 1 < L.length := by omega
      exact no_elem_between_sorted hL hp1_lt (hS i)
        (by convert h_gt using 2) (by convert h_lt using 2)
    · -- H.times i = L[p]: contradicts hs_not
      have hmem : H.times i ∈ H.partitionFinset :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rw [h_eq] at hmem
      exact hs_not hmem

/-- Removing a non-partition point from S doesn't change the refined sum.
    This is the key telescoping lemma: the value (via valueAtTime) is
    constant between partition times, so the BM increments telescope. -/
theorem refinedSum_erase_nonpartition (H : SimpleProcess F) (Y : IntegratorProcess Ω)
    (t : ℝ) (ω : Ω) (S : Finset ℝ) (s : ℝ)
    (hs_in : s ∈ S) (hs_not : s ∉ H.partitionFinset)
    (hS : ∀ i : Fin H.n, H.times i ∈ S) :
    H.refinedSum Y t ω (S.sort (· ≤ ·)) =
    H.refinedSum Y t ω ((S.erase s).sort (· ≤ ·)) := by
  rw [sort_erase_comm S s hs_in]
  set L := S.sort (· ≤ ·) with hL_def
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted : L.SortedLT := Finset.sortedLT_sort _
  have hs_mem_L : s ∈ L := by rw [hL_def]; exact (Finset.mem_sort _).mpr hs_in
  have hS_L : ∀ i : Fin H.n, H.times i ∈ L :=
    fun i => by rw [hL_def]; exact (Finset.mem_sort _).mpr (hS i)
  rw [← List.eraseIdx_idxOf_eq_erase s L]
  set p := L.idxOf s with hp_def
  have hp_lt : p < L.length := List.idxOf_lt_length_of_mem hs_mem_L
  have hLp_eq : L[p] = s := List.getElem_idxOf hp_lt
  have hLp_not : L[p] ∉ H.partitionFinset := hLp_eq ▸ hs_not
  have hlen_e : (L.eraseIdx p).length + 1 = L.length := List.length_eraseIdx_add_one hp_lt
  set m := (L.eraseIdx p).length with hm_def
  have hLm : L.length = m + 1 := by omega
  -- Define the term function for the original sum (indexed by Fin (m+1))
  let F : Fin (m + 1) → ℝ := fun k =>
    if hk : (k : ℕ) + 1 < m + 1 then
      H.valueAtTime (L[k.val]'(by omega)) ω *
        (Y.process (min (L[k.val + 1]'(by omega)) t) ω -
         Y.process (min (L[k.val]'(by omega)) t) ω)
    else 0
  -- The original refinedSum equals Σ F
  have hsum_orig : H.refinedSum Y t ω L = ∑ k : Fin (m + 1), F k := by
    unfold refinedSum
    exact Fintype.sum_equiv (Fin.castOrderIso hLm).toEquiv _ _ fun k => by
      simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, F]
      by_cases hk : (k : ℕ) + 1 < L.length
      · simp only [dif_pos hk, List.get_eq_getElem, Fin.cast, Fin.val_mk]
        rw [dif_pos (show (k : ℕ) + 1 < m + 1 from by omega)]
      · have hk' : ¬((Fin.cast hLm k : ℕ) + 1 < m + 1) := by simp [Fin.cast]; omega
        simp only [dif_neg hk, dif_neg hk']
  -- Define the term function for the erased sum (indexed by Fin m)
  let G : Fin m → ℝ := fun k =>
    if hk : (k : ℕ) + 1 < m then
          H.valueAtTime ((L.eraseIdx p)[k.val]'(by omega)) ω *
        (Y.process (min ((L.eraseIdx p)[k.val + 1]'(by omega)) t) ω -
         Y.process (min ((L.eraseIdx p)[k.val]'(by omega)) t) ω)
    else 0
  -- The erased refinedSum equals Σ G
  have hsum_erase : H.refinedSum Y t ω (L.eraseIdx p) = ∑ k : Fin m, G k := by
    unfold refinedSum; rfl
  rw [hsum_orig, hsum_erase]
  -- Decompose: Σ F = F(⟨p,_⟩) + Σ_{k : Fin m} F(⟨p,_⟩.succAbove k)
  set pfin : Fin (m + 1) := ⟨p, by omega⟩
  rw [Fin.sum_univ_succAbove _ pfin]
  -- Goal: F pfin + Σ (F ∘ pfin.succAbove) = Σ G
  -- Helper: getElem_eraseIdx to access erased list elements
  have h_eraseIdx : ∀ (j : ℕ) (hj : j < m),
      (L.eraseIdx p)[j] = if j < p then L[j] else L[j + 1] := by
    intro j hj; exact List.getElem_eraseIdx (by omega)
  -- Helper: succAbove values
  have h_succAbove : ∀ k : Fin m,
      (pfin.succAbove k).val = if k.val < p then k.val else k.val + 1 := by
    intro k
    by_cases hk : k.castSucc < pfin
    · rw [Fin.succAbove_of_castSucc_lt _ _ hk]; simp [Fin.castSucc, Fin.lt_def] at hk ⊢; exact hk
    · push_neg at hk
      rw [Fin.succAbove_of_le_castSucc _ _ hk]; simp [Fin.succ, Fin.castSucc, Fin.le_def] at hk ⊢
      omega
  -- Helper: G(k) = F(succAbove k) when k+1 ≠ p or p = 0
  have h_match : ∀ k : Fin m, (k.val + 1 ≠ p ∨ p = 0) → G k = F (pfin.succAbove k) := by
    intro k hcond
    have hsa := h_succAbove k
    by_cases hkp : k.val < p
    · -- k < p: succAbove has value k
      rw [if_pos hkp] at hsa  -- hsa : succAbove val = k.val
      have hk1p : k.val + 1 < p := by omega
      -- k+1 < m follows from k+1 < p ≤ m
      have hk1m : k.val + 1 < m := by omega
      -- Both dif conditions hold; unfold G and F
      have hG : G k = H.valueAtTime (L.eraseIdx p)[k.val] ω *
          (Y.process (min (L.eraseIdx p)[k.val + 1] t) ω -
           Y.process (min (L.eraseIdx p)[k.val] t) ω) := dif_pos hk1m
      have hF : F (pfin.succAbove k) = H.valueAtTime L[(pfin.succAbove k).val] ω *
          (Y.process (min L[(pfin.succAbove k).val + 1] t) ω -
           Y.process (min L[(pfin.succAbove k).val] t) ω) := dif_pos (by omega)
      rw [hG, hF, h_eraseIdx k.val k.isLt, if_pos hkp,
          h_eraseIdx (k.val + 1) hk1m, if_pos hk1p]
      simp only [hsa]
    · -- k ≥ p: succAbove has value k + 1
      push_neg at hkp
      rw [if_neg (by omega : ¬(k.val < p))] at hsa  -- hsa : succAbove val = k.val + 1
      by_cases hk1 : k.val + 1 < m
      · -- Both conditions hold
        have hG : G k = H.valueAtTime (L.eraseIdx p)[k.val] ω *
            (Y.process (min (L.eraseIdx p)[k.val + 1] t) ω -
             Y.process (min (L.eraseIdx p)[k.val] t) ω) := dif_pos hk1
        have hF : F (pfin.succAbove k) = H.valueAtTime L[(pfin.succAbove k).val] ω *
            (Y.process (min L[(pfin.succAbove k).val + 1] t) ω -
             Y.process (min L[(pfin.succAbove k).val] t) ω) := dif_pos (by omega)
        rw [hG, hF, h_eraseIdx k.val k.isLt, if_neg (by omega : ¬(k.val < p)),
            h_eraseIdx (k.val + 1) hk1, if_neg (by omega : ¬(k.val + 1 < p))]
        simp only [hsa]
      · -- Both conditions fail
        have hG : G k = 0 := dif_neg hk1
        have hF : F (pfin.succAbove k) = 0 := dif_neg (by omega)
        rw [hG, hF]
  -- Main proof by cases on p
  by_cases hp0 : p = 0
  · -- Case p = 0: F pfin = 0 (valueAtTime = 0), G = F ∘ succAbove
    have hFp : F pfin = 0 := by
      by_cases hm0 : (pfin : ℕ) + 1 < m + 1
      · have hF_exp : F pfin = H.valueAtTime (L[(pfin : ℕ)]'(by omega)) ω *
            (Y.process (min (L[(pfin : ℕ) + 1]'(by omega)) t) ω -
             Y.process (min (L[(pfin : ℕ)]'(by omega)) t) ω) := dif_pos hm0
        rw [hF_exp]
        have hval : H.valueAtTime (L[0]'(by omega)) = fun _ => 0 := by
          by_cases hn0 : H.n = 0
          · unfold valueAtTime; rw [dif_neg]; push_neg
            intro j; exact absurd j.isLt (by omega)
          · apply valueAtTime_before H (by omega)
            have h0 := hS_L ⟨0, by omega⟩
            rw [List.mem_iff_getElem] at h0
            obtain ⟨q, hq, hq_eq⟩ := h0
            by_cases hq0 : q = 0
            · exfalso; apply hLp_not
              have : L[p] = L[q] := by congr 1; omega
              rw [this, hq_eq]
              exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
            · calc L[0]'(by omega) < L[q]'hq :=
                    hL_sorted.strictMono_get (show (⟨0, by omega⟩ : Fin L.length) <
                      ⟨q, hq⟩ from by simp [Fin.lt_def]; omega)
                _ = H.times ⟨0, by omega⟩ := hq_eq
        simp only [show (pfin : ℕ) = 0 from hp0, hval]; ring
      · exact dif_neg hm0
    rw [hFp, zero_add]
    exact Finset.sum_congr rfl fun k _ => (h_match k (Or.inr hp0)).symm
  · by_cases hpm : p = m
    · -- Case p = m: F pfin = 0 (last term condition fails)
      have hFp : F pfin = 0 := dif_neg (by change ¬(p + 1 < m + 1); omega)
      rw [hFp, zero_add]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk1 : k.val + 1 < m
      · -- k+1 < m ≤ p: h_match applies (k+1 ≠ p since k+1 < m = p)
        exact (h_match k (Or.inl (by omega))).symm
      · -- k+1 ≥ m, so k = m-1: G = 0, show F(succAbove k) = 0 too
        have hkm : k.val = m - 1 := by omega
        have hG0 : G k = 0 := dif_neg hk1
        -- succAbove k has value k.val (since k.val < p = m)
        have hsa := h_succAbove k
        rw [if_pos (show k.val < p from by omega)] at hsa
        -- F(succAbove k): condition k.val + 1 < m+1, true since k.val < m
        have hF_exp : F (pfin.succAbove k) = H.valueAtTime L[(pfin.succAbove k).val] ω *
            (Y.process (min L[(pfin.succAbove k).val + 1] t) ω -
             Y.process (min L[(pfin.succAbove k).val] t) ω) := dif_pos (by omega)
        rw [hG0, hF_exp]; symm
        -- valueAtTime(L[m-1]) = 0 (past last active interval)
        have hval : H.valueAtTime (L[m - 1]'(by omega)) = fun _ => 0 := by
          by_cases hn0 : H.n = 0
          · unfold valueAtTime; rw [dif_neg]; push_neg
            intro j; exact absurd j.isLt (by omega)
          · apply valueAtTime_after H (by omega : H.n ≥ 1)
            have h_last := hS_L ⟨H.n - 1, by omega⟩
            rw [List.mem_iff_getElem] at h_last
            obtain ⟨q, hq, hq_eq⟩ := h_last
            have hq_le : q ≤ m - 1 := by
              by_contra hc; push_neg at hc
              have hqp : q = p := by omega
              subst hqp
              have hmem : H.times ⟨H.n - 1, by omega⟩ ∈ H.partitionFinset :=
                Finset.mem_image.mpr ⟨⟨H.n - 1, by omega⟩, Finset.mem_univ _, rfl⟩
              rw [← hq_eq] at hmem
              exact hLp_not hmem
            calc H.times ⟨H.n - 1, by omega⟩
                = L[q]'hq := hq_eq.symm
              _ ≤ L[m - 1]'(by omega) :=
                  hL_sorted.strictMono_get.monotone (show (⟨q, hq⟩ : Fin L.length) ≤
                    ⟨m - 1, by omega⟩ from hq_le)
        have hval_pt := congr_fun hval ω
        simp only [hsa, hkm, hval_pt]; ring
    · -- Case 0 < p < m: telescoping
      have hp_pos : 0 < p := by omega
      have hp_lt_m : p < m := by omega
      suffices h_telescope : (∑ k : Fin m, G k) = F pfin + ∑ k : Fin m, F (pfin.succAbove k) by
        linarith
      -- Isolate term p-1 from both sums
      have hp1_mem : (⟨p - 1, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hp1_mem, ← Finset.add_sum_erase _ _ hp1_mem]
      -- The sums over k ≠ p-1 are equal (G(k) = F(succAbove k) for k ≠ p-1)
      have h_rest : ∀ k ∈ Finset.univ.erase (⟨p - 1, by omega⟩ : Fin m),
          G k = F (pfin.succAbove k) := by
        intro k hk
        apply h_match
        rw [Finset.mem_erase] at hk
        left; intro heq; exact hk.1 (Fin.ext (show k.val = p - 1 by omega))
      rw [Finset.sum_congr rfl h_rest]
      -- Suffices: G(p-1) = F pfin + F(succAbove(p-1))
      suffices h_key : G ⟨p - 1, by omega⟩ =
          F pfin + F (pfin.succAbove ⟨p - 1, by omega⟩) by linarith
      -- Key: valueAtTime is constant at the non-partition point
      have hv_eq := valueAtTime_eq_at_nonpartition H hL_sorted hp_lt hp_pos hLp_not hS_L
      have hv_pt : H.valueAtTime (L[p]'hp_lt) ω =
          H.valueAtTime (L[p - 1]'(by omega)) ω := (congr_fun hv_eq ω).symm
      -- succAbove ⟨p-1, _⟩ has value p-1 (since p-1 < p)
      have hsa := h_succAbove ⟨p - 1, by omega⟩
      simp only [show p - 1 < p from by omega, ite_true] at hsa
      -- Compute the three terms
      -- Precompute eraseIdx equalities (avoiding dependent type rewrites inside getElem)
      have he_pm1 : (L.eraseIdx p)[p - 1] = L[p - 1] :=
        (h_eraseIdx (p - 1) (by omega)).trans (if_pos (by omega))
      have he_pp1 : (L.eraseIdx p)[(p - 1) + 1] = L[p + 1] := by
        have := h_eraseIdx ((p - 1) + 1) (by omega)
        rw [if_neg (show ¬((p - 1) + 1 < p) from by omega)] at this
        rw [this]; congr 1; omega
      -- Step 1: Unfold G at p-1 using dif_pos (G is a let-binding, rw can't see through it)
      have hG_step : G ⟨p - 1, by omega⟩ =
          H.valueAtTime ((L.eraseIdx p)[p - 1]) ω *
            (Y.process (min ((L.eraseIdx p)[(p - 1) + 1]) t) ω -
             Y.process (min ((L.eraseIdx p)[p - 1]) t) ω) :=
        dif_pos (show (p - 1 : ℕ) + 1 < m from by omega)
      have hG_val : G ⟨p - 1, by omega⟩ =
          H.valueAtTime (L[p - 1]'(by omega)) ω *
            (Y.process (min (L[p + 1]'(by omega)) t) ω -
             Y.process (min (L[p - 1]'(by omega)) t) ω) := by
        rw [hG_step, he_pm1, he_pp1]
      -- Step 2: Unfold F at pfin
      have hFp_val : F pfin =
          H.valueAtTime (L[p]'(by omega)) ω *
            (Y.process (min (L[p + 1]'(by omega)) t) ω -
             Y.process (min (L[p]'(by omega)) t) ω) :=
        dif_pos (show p + 1 < m + 1 from by omega)
      -- Step 3: Unfold F at succAbove (p-1)
      have hFsa_val : F (pfin.succAbove ⟨p - 1, by omega⟩) =
          H.valueAtTime (L[p - 1]'(by omega)) ω *
            (Y.process (min (L[p]'(by omega)) t) ω -
             Y.process (min (L[p - 1]'(by omega)) t) ω) :=
        calc F (pfin.succAbove ⟨p - 1, by omega⟩)
          _ = F ⟨p - 1, by omega⟩ := congrArg F (Fin.ext hsa)
          _ = H.valueAtTime (L[p - 1]'(by omega)) ω *
                (Y.process (min (L[(p - 1) + 1]'(by omega)) t) ω -
                 Y.process (min (L[p - 1]'(by omega)) t) ω) :=
              dif_pos (show (p - 1 : ℕ) + 1 < m + 1 from by omega)
          _ = H.valueAtTime (L[p - 1]'(by omega)) ω *
                (Y.process (min (L[p]'(by omega)) t) ω -
                 Y.process (min (L[p - 1]'(by omega)) t) ω) := by
              simp only [Nat.sub_add_cancel hp_pos]
      rw [hG_val, hFp_val, hFsa_val, hv_pt]; ring

/-! ## Refinement preserves integral: the core inductive proof -/

/-- The stochastic integral of a simple process, computed using the min formulation,
    can be expressed as a Finset sum over a refinement of the partition.
    This is the fundamental "refinement preserves integral" theorem.

    Proof by induction on |S \ partitionFinset H|. -/
theorem refinement_preserves_integralAgainst
    (H : SimpleProcess F) (Y : IntegratorProcess Ω)
    (t : ℝ) (ω : Ω)
    (S : Finset ℝ)
    (hS : ∀ i : Fin H.n, H.times i ∈ S) :
    let sorted := S.sort (· ≤ ·)
    H.integralAgainst Y t ω =
    ∑ k : Fin sorted.length, if hk : (k : ℕ) + 1 < sorted.length then
      H.valueAtTime (sorted.get k) ω *
        (Y.process (min (sorted.get ⟨(k : ℕ) + 1, hk⟩) t) ω -
         Y.process (min (sorted.get k) t) ω)
    else 0 := by
  intro sorted
  change H.integralAgainst Y t ω = H.refinedSum Y t ω (S.sort (· ≤ ·))
  -- Induction on (S \ partitionFinset H).card
  suffices ∀ (m : ℕ) (T : Finset ℝ),
      (T \ H.partitionFinset).card ≤ m →
      (∀ i : Fin H.n, H.times i ∈ T) →
      H.integralAgainst Y t ω = H.refinedSum Y t ω (T.sort (· ≤ ·)) by
    exact this _ S le_rfl hS
  intro m
  induction m with
  | zero =>
    intro T hcard hT
    -- T \ partitionFinset = ∅, so T ⊆ partitionFinset
    have hT_sub : T ⊆ H.partitionFinset := by
      intro x hx; by_contra h
      have : x ∈ T \ H.partitionFinset := Finset.mem_sdiff.mpr ⟨hx, h⟩
      have := Finset.card_pos.mpr ⟨x, this⟩; omega
    -- Combined with hT, T = partitionFinset
    have hT_eq : T = H.partitionFinset :=
      Finset.Subset.antisymm hT_sub (fun x hx => by
        simp only [partitionFinset, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨i, rfl⟩ := hx; exact hT i)
    rw [hT_eq]; exact refinedSum_partition_base H Y t ω
  | succ m ih =>
    intro T hcard hT
    by_cases hextra : (T \ H.partitionFinset).Nonempty
    · -- Pick an extra point s ∈ T \ partitionFinset
      obtain ⟨s, hs_mem⟩ := hextra
      rw [Finset.mem_sdiff] at hs_mem
      -- (T.erase s) has fewer extra points
      have h_erase_card : (T.erase s \ H.partitionFinset).card ≤ m := by
        have : T.erase s \ H.partitionFinset = (T \ H.partitionFinset).erase s := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hs_mem)]
        omega
      -- T.erase s still contains all partition times
      have h_erase_T : ∀ i : Fin H.n, H.times i ∈ T.erase s := by
        intro i
        rw [Finset.mem_erase]
        refine ⟨?_, hT i⟩
        intro heq
        exact hs_mem.2 (heq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      -- By IH and telescoping
      calc H.integralAgainst Y t ω
          = H.refinedSum Y t ω ((T.erase s).sort (· ≤ ·)) :=
            ih (T.erase s) h_erase_card h_erase_T
        _ = H.refinedSum Y t ω (T.sort (· ≤ ·)) :=
            (refinedSum_erase_nonpartition H Y t ω T s hs_mem.1 hs_mem.2 hT).symm
    · -- T \ partitionFinset is empty: same as base case
      rw [Finset.not_nonempty_iff_eq_empty] at hextra
      have hT_sub : T ⊆ H.partitionFinset :=
        Finset.sdiff_eq_empty_iff_subset.mp hextra
      have hT_eq : T = H.partitionFinset :=
        Finset.Subset.antisymm hT_sub (fun x hx => by
          simp only [partitionFinset, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨i, rfl⟩ := hx; exact hT i)
      rw [hT_eq]; exact refinedSum_partition_base H Y t ω

/-- Brownian stochastic integration is unchanged by refining the partition. -/
theorem refinement_preserves_integral
    (H : SimpleProcess F) (W : BrownianMotion Ω μ)
    (t : ℝ) (ω : Ω)
    (S : Finset ℝ)
    (hS : ∀ i : Fin H.n, H.times i ∈ S) :
    let sorted := S.sort (· ≤ ·)
    H.stochasticIntegral_at W t ω =
    ∑ k : Fin sorted.length, if hk : (k : ℕ) + 1 < sorted.length then
      H.valueAtTime (sorted.get k) ω *
        (W.process (min (sorted.get ⟨(k : ℕ) + 1, hk⟩) t) ω -
         W.process (min (sorted.get k) t) ω)
    else 0 := by
  intro sorted
  rw [stochasticIntegral_at_eq_integralAgainst]
  exact refinement_preserves_integralAgainst H (brownianIntegratorProcess W)
    t ω S hS

/-- H₁ partition times are in the merged finset. -/
theorem h1_times_mem_mergedFinset (H₁ H₂ : SimpleProcess F) (i : Fin H₁.n) :
    H₁.times i ∈ mergedFinset H₁ H₂ :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- H₂ partition times are in the merged finset. -/
theorem h2_times_mem_mergedFinset (H₁ H₂ : SimpleProcess F) (i : Fin H₂.n) :
    H₂.times i ∈ mergedFinset H₁ H₂ :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- Merged process times are in the merged finset. -/
theorem mergedProcess_times_mem (H₁ H₂ : SimpleProcess F) (a b : ℝ)
    (i : Fin (mergedProcess H₁ H₂ a b).n) :
    (mergedProcess H₁ H₂ a b).times i ∈ mergedFinset H₁ H₂ := by
  -- (mergedProcess).times i = (mergedList).get (i.cast ...) ∈ mergedList = (mergedFinset).sort
  have hmem := List.get_mem (mergedList H₁ H₂)
    (i.cast (mergedList_length (F := F) H₁ H₂).symm)
  simp only [mergedList, Finset.mem_sort] at hmem
  exact hmem

/-- The refinedSum of the merged process decomposes as a linear combination.
    This is the key algebraic identity: on the merged partition,
    `(mergedProcess).valueAtTime = a * H₁.valueAtTime + b * H₂.valueAtTime`. -/
theorem mergedProcess_refinedSum_eq (H₁ H₂ : SimpleProcess F)
    (W : BrownianMotion Ω μ) (a b : ℝ) (t : ℝ) (ω : Ω) :
    (mergedProcess H₁ H₂ a b).refinedSum (brownianIntegratorProcess W) t ω
      (mergedList H₁ H₂) =
    a * H₁.refinedSum (brownianIntegratorProcess W) t ω (mergedList H₁ H₂) +
    b * H₂.refinedSum (brownianIntegratorProcess W) t ω (mergedList H₁ H₂) := by
  unfold refinedSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k : ℕ) + 1 < (mergedList H₁ H₂).length
  · simp only [dif_pos hk]
    -- Key: at a partition time, the merged process's valueAtTime decomposes
    suffices hval : (mergedProcess H₁ H₂ a b).valueAtTime ((mergedList H₁ H₂).get k) ω =
        a * H₁.valueAtTime ((mergedList H₁ H₂).get k) ω +
        b * H₂.valueAtTime ((mergedList H₁ H₂).get k) ω by
      rw [hval]; ring
    -- Use valueAtTime_in_interval: L.get k ∈ [times(k), times(k+1)) of merged process
    have hlen := mergedList_length (F := F) H₁ H₂
    have hk_n : k.val < (mergedProcess H₁ H₂ a b).n := by
      change k.val < mergedLen H₁ H₂; rw [← hlen]; exact k.isLt
    have hk1_n : k.val + 1 < (mergedProcess H₁ H₂ a b).n := by
      change k.val + 1 < mergedLen H₁ H₂; rw [← hlen]; exact hk
    -- By proof irrelevance, (mergedProcess).times ⟨k.val, hk_n⟩ is def-eq to L.get k,
    -- and (mergedProcess).values ⟨k.val, hk_n⟩ ω is def-eq to a * v₁ + b * v₂
    exact congr_fun (valueAtTime_in_interval (mergedProcess H₁ H₂ a b) hk1_n
      (le_refl _)
      ((mergedProcess H₁ H₂ a b).increasing ⟨k.val, hk_n⟩ ⟨k.val + 1, hk1_n⟩
        (by simp [Fin.lt_def]))) ω
  · simp only [dif_neg hk, mul_zero, zero_add]

/-- The integral of the merged process equals the linear combination.
    Proof: Rewrite all three integrals as refinedSums over the merged partition,
    then use the algebraic identity mergedProcess_refinedSum_eq. -/
theorem mergedProcess_integral_eq
    (H₁ H₂ : SimpleProcess F) (W : BrownianMotion Ω μ) (a b : ℝ)
    (t : ℝ) (ω : Ω) :
    (mergedProcess H₁ H₂ a b).stochasticIntegral_at W t ω =
    a * H₁.stochasticIntegral_at W t ω + b * H₂.stochasticIntegral_at W t ω := by
  -- Rewrite all three integrals as refinedSums over the merged partition
  have hM := refinement_preserves_integral (mergedProcess H₁ H₂ a b) W t ω
    (mergedFinset H₁ H₂) (mergedProcess_times_mem H₁ H₂ a b)
  have h1 := refinement_preserves_integral H₁ W t ω
    (mergedFinset H₁ H₂) (h1_times_mem_mergedFinset H₁ H₂)
  have h2 := refinement_preserves_integral H₂ W t ω
    (mergedFinset H₁ H₂) (h2_times_mem_mergedFinset H₁ H₂)
  rw [hM, h1, h2]
  exact mergedProcess_refinedSum_eq H₁ H₂ W a b t ω

/-! ## Merged Process valueAtTime Linearity -/
/-- No merged finset element lies strictly between consecutive merged times. -/
private theorem no_mergedFinset_in_Ioo (H₁ H₂ : SimpleProcess F) {k : ℕ}
    (hk : k + 1 < (mergedList H₁ H₂).length)
    {x : ℝ} (hx_mem : x ∈ mergedFinset H₁ H₂)
    (hx_lo : (mergedList H₁ H₂)[k] < x)
    (hx_hi : x < (mergedList H₁ H₂)[k + 1]) : False := by
  have hsorted := mergedList_sortedLT H₁ H₂
  have hx_in : x ∈ mergedList H₁ H₂ := (Finset.mem_sort _).mpr hx_mem
  obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem hx_in
  rw [← hp_eq] at hx_lo hx_hi
  have h1 : k < p := by
    by_contra h; push_neg at h
    rcases h.eq_or_lt with rfl | h
    · exact lt_irrefl _ hx_lo
    · exact absurd hx_lo (not_lt.mpr (le_of_lt
        (hsorted.strictMono_get
          (show (⟨p, hp_lt⟩ : Fin _) < ⟨k, by omega⟩ from h))))
  have h2 : p < k + 1 := by
    by_contra h; push_neg at h
    rcases h.eq_or_lt with rfl | h
    · exact lt_irrefl _ hx_hi
    · exact absurd hx_hi (not_lt.mpr (le_of_lt
        (hsorted.strictMono_get
          (show (⟨k + 1, hk⟩ : Fin _) < ⟨p, hp_lt⟩ from h))))
  omega

/-- valueAtTime of H₁ is constant on merged intervals. -/
private theorem H1_valueAtTime_const_on_merged
    (H₁ H₂ : SimpleProcess F) {k : ℕ}
    (hk : k + 1 < (mergedList H₁ H₂).length) {s : ℝ}
    (hs_lo : (mergedList H₁ H₂)[k] ≤ s)
    (hs_hi : s < (mergedList H₁ H₂)[k + 1]) :
    H₁.valueAtTime (mergedList H₁ H₂)[k] = H₁.valueAtTime s := by
  rcases eq_or_lt_of_le hs_lo with rfl | h_lt
  · rfl
  · apply valueAtTime_eq_no_partition_in_Ioc H₁ h_lt
    intro i ⟨hlo, hhi⟩
    exact no_mergedFinset_in_Ioo H₁ H₂ hk
      (times_mem_merged₁ H₁ H₂ i) hlo (lt_of_le_of_lt hhi hs_hi)

/-- valueAtTime of H₂ is constant on merged intervals. -/
private theorem H2_valueAtTime_const_on_merged
    (H₁ H₂ : SimpleProcess F) {k : ℕ}
    (hk : k + 1 < (mergedList H₁ H₂).length) {s : ℝ}
    (hs_lo : (mergedList H₁ H₂)[k] ≤ s)
    (hs_hi : s < (mergedList H₁ H₂)[k + 1]) :
    H₂.valueAtTime (mergedList H₁ H₂)[k] = H₂.valueAtTime s := by
  rcases eq_or_lt_of_le hs_lo with rfl | h_lt
  · rfl
  · apply valueAtTime_eq_no_partition_in_Ioc H₂ h_lt
    intro j ⟨hlo, hhi⟩
    exact no_mergedFinset_in_Ioo H₁ H₂ hk
      (times_mem_merged₂ H₁ H₂ j) hlo (lt_of_le_of_lt hhi hs_hi)

/-- Find a merged interval containing s between two known list positions.
    Uses ℕ indices with explicit bounds to avoid Fin proof-irrelevance issues. -/
private theorem find_merged_interval {L : List ℝ} (_hL : L.SortedLT)
    {p q : ℕ} (hp : p < L.length) (hq : q < L.length) (hpq : p < q)
    {s : ℝ} (hp_le : L[p] ≤ s) (hs_lt : s < L[q]) :
    ∃ k, ∃ hk1 : k + 1 < L.length, p ≤ k ∧
      L[k] ≤ s ∧ s < L[k + 1] := by
  obtain ⟨d, hd⟩ : ∃ d, q - p = d + 1 := ⟨q - p - 1, by omega⟩
  induction d generalizing p q with
  | zero =>
    have : q = p + 1 := by omega
    subst this
    exact ⟨p, hq, le_refl _, hp_le, hs_lt⟩
  | succ d ih =>
    have hp1_lt : p + 1 < L.length := by omega
    by_cases h : s < L[p + 1]
    · exact ⟨p, hp1_lt, le_refl _, hp_le, h⟩
    · push_neg at h
      obtain ⟨k, hk1, hkp, hk_le, hk_lt⟩ := ih hp1_lt hq (by omega) h hs_lt (by omega)
      exact ⟨k, hk1, by omega, hk_le, hk_lt⟩

/-- If s is in an original process interval, it is in a merged interval. -/
private theorem original_interval_implies_merged
    (H₁ H₂ : SimpleProcess F) (a b : ℝ) {s t_lo t_hi : ℝ}
    (h_lo_mem : t_lo ∈ mergedFinset H₁ H₂)
    (h_hi_mem : t_hi ∈ mergedFinset H₁ H₂)
    (hs_lo : t_lo ≤ s) (hs_hi : s < t_hi) :
    ∃ (k : Fin (mergedProcess H₁ H₂ a b).n)
      (_ : (k : ℕ) + 1 < (mergedProcess H₁ H₂ a b).n),
      (mergedProcess H₁ H₂ a b).times k ≤ s ∧
      s < (mergedProcess H₁ H₂ a b).times ⟨(k : ℕ) + 1, ‹_›⟩ := by
  set M := mergedProcess H₁ H₂ a b
  set L := mergedList H₁ H₂
  have h_lo_in : t_lo ∈ L := (Finset.mem_sort _).mpr h_lo_mem
  have h_hi_in : t_hi ∈ L := (Finset.mem_sort _).mpr h_hi_mem
  obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem h_lo_in
  obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem h_hi_in
  rw [← hp_eq] at hs_lo
  rw [← hq_eq] at hs_hi
  have hpq : p < q := by
    by_contra h; push_neg at h
    rcases h.eq_or_lt with rfl | h
    · linarith
    · have := (mergedList_sortedLT H₁ H₂).strictMono_get
        (show (⟨q, hq_lt⟩ : Fin _) < ⟨p, hp_lt⟩ from h)
      simp [List.get_eq_getElem] at this
      linarith
  obtain ⟨k, hk1, _, hk_le, hk_lt⟩ := find_merged_interval
    (mergedList_sortedLT H₁ H₂) hp_lt hq_lt hpq hs_lo hs_hi
  have hk_n : k < M.n := by
    change k < mergedLen H₁ H₂; rw [← mergedList_length]; omega
  have hk1_n : k + 1 < M.n := by
    change k + 1 < mergedLen H₁ H₂; rw [← mergedList_length]; exact hk1
  refine ⟨⟨k, hk_n⟩, hk1_n, ?_, ?_⟩
  · show L.get ((⟨k, hk_n⟩ : Fin M.n).cast (mergedList_length H₁ H₂).symm) ≤ s
    simp [List.get_eq_getElem]; exact hk_le
  · show s < L.get ((⟨k + 1, hk1_n⟩ : Fin M.n).cast (mergedList_length H₁ H₂).symm)
    simp [List.get_eq_getElem]; exact hk_lt

/-- The valueAtTime of the merged process equals the linear combination
    of the original processes' valueAtTime, pointwise for all s and ω. -/
theorem mergedProcess_valueAtTime_linear
    (H₁ H₂ : SimpleProcess F) (a b : ℝ) (s : ℝ) (ω : Ω) :
    (mergedProcess H₁ H₂ a b).valueAtTime s ω =
    a * H₁.valueAtTime s ω + b * H₂.valueAtTime s ω := by
  set M := mergedProcess H₁ H₂ a b
  set L := mergedList H₁ H₂
  by_cases h_in : ∃ (k : Fin M.n) (_ : (k : ℕ) + 1 < M.n),
      M.times k ≤ s ∧ s < M.times ⟨(k : ℕ) + 1, ‹_›⟩
  · obtain ⟨k, hk1, hs_lo, hs_hi⟩ := h_in
    rw [valueAtTime_in_interval M hk1 hs_lo hs_hi]
    show a * H₁.valueAtTime
           (L.get (k.cast (mergedList_length H₁ H₂).symm)) ω +
         b * H₂.valueAtTime
           (L.get (k.cast (mergedList_length H₁ H₂).symm)) ω =
         a * H₁.valueAtTime s ω + b * H₂.valueAtTime s ω
    have hk_lt : (k : ℕ) + 1 < L.length := by rw [mergedList_length]; exact hk1
    have hget : L.get (k.cast (mergedList_length H₁ H₂).symm) =
        L[(k : ℕ)] := by simp [List.get_eq_getElem]
    have ht_k : M.times k = L[(k : ℕ)] := hget
    have ht_k1 : M.times ⟨(k : ℕ) + 1, hk1⟩ = L[(k : ℕ) + 1] := by
      show L.get ((⟨(k : ℕ) + 1, hk1⟩ : Fin M.n).cast
        (mergedList_length H₁ H₂).symm) = L[(k : ℕ) + 1]
      simp [List.get_eq_getElem]
    rw [ht_k] at hs_lo; rw [ht_k1] at hs_hi
    rw [hget,
      congr_fun (H1_valueAtTime_const_on_merged H₁ H₂ hk_lt hs_lo hs_hi) ω,
      congr_fun (H2_valueAtTime_const_on_merged H₁ H₂ hk_lt hs_lo hs_hi) ω]
  · -- M.valueAtTime s = 0 since s is not in any merged interval
    have hM_zero : M.valueAtTime s ω = 0 := by
      unfold valueAtTime; simp only [dif_neg h_in]
    have hH₁_zero : H₁.valueAtTime s ω = 0 := by
      unfold valueAtTime; simp only
      split
      next h =>
        exfalso; obtain ⟨j, hj, hj_lo, hj_hi⟩ := h
        exact h_in (original_interval_implies_merged H₁ H₂ a b
          (times_mem_merged₁ H₁ H₂ j)
          (times_mem_merged₁ H₁ H₂ ⟨(j : ℕ) + 1, hj⟩) hj_lo hj_hi)
      next => rfl
    have hH₂_zero : H₂.valueAtTime s ω = 0 := by
      unfold valueAtTime; simp only
      split
      next h =>
        exfalso; obtain ⟨j, hj, hj_lo, hj_hi⟩ := h
        exact h_in (original_interval_implies_merged H₁ H₂ a b
          (times_mem_merged₂ H₁ H₂ j)
          (times_mem_merged₂ H₁ H₂ ⟨(j : ℕ) + 1, hj⟩) hj_lo hj_hi)
      next => rfl
    rw [hM_zero, hH₁_zero, hH₂_zero, mul_zero, mul_zero, add_zero]


/-! ## Simple Process Linearity -/
/-! ## Scaling simple processes -/

/-- Scale a simple process by a constant: multiply all values by `c`.
    The partition times are unchanged. -/
def scale (c : ℝ) (H : SimpleProcess F) : SimpleProcess F where
  n := H.n
  times := H.times
  values := fun i ω => c * H.values i ω
  increasing := H.increasing
  adapted := fun i => measurable_const.mul (H.adapted i)

/-- Scaling commutes with the time-parameterized stochastic integral (pointwise). -/
theorem stochasticIntegral_at_scale (c : ℝ) (H : SimpleProcess F)
    (W : BrownianMotion Ω μ) (t : ℝ) (ω : Ω) :
    (H.scale c).stochasticIntegral_at W t ω =
    c * H.stochasticIntegral_at W t ω := by
  unfold stochasticIntegral_at scale
  simp only
  rw [Finset.mul_sum]
  congr 1; ext i
  by_cases h : (i : ℕ) + 1 < H.n
  · simp only [dif_pos h]
    by_cases h_full : H.times ⟨(i : ℕ) + 1, h⟩ ≤ t
    · simp only [if_pos h_full]; ring
    · simp only [if_neg h_full]
      by_cases h_start : H.times i ≤ t
      · simp only [if_pos h_start]; ring
      · simp only [if_neg h_start]; ring
  · simp only [dif_neg h]; ring

/-- Scaling commutes with the full stochastic integral (pointwise). -/
theorem stochasticIntegral_scale (c : ℝ) (H : SimpleProcess F)
    (W : BrownianMotion Ω μ) (ω : Ω) :
    (H.scale c).stochasticIntegral W ω =
    c * H.stochasticIntegral W ω := by
  unfold stochasticIntegral scale
  simp only
  rw [Finset.mul_sum]
  congr 1; ext i
  by_cases h : (i : ℕ) + 1 < H.n
  · simp only [dif_pos h]; ring
  · simp only [dif_neg h]; ring

/-- Scaled process preserves adaptedness at BM filtration times. -/
theorem scale_adapted_BM (c : ℝ) (H : SimpleProcess F) (W : BrownianMotion Ω μ)
    (hH : ∀ i : Fin H.n,
      @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i)) :
    ∀ i : Fin (H.scale c).n,
      @Measurable Ω ℝ (W.F.σ_algebra ((H.scale c).times i)) _ ((H.scale c).values i) := by
  intro i
  simp only [scale]
  exact measurable_const.mul (hH i)

/-- Scaled process preserves boundedness. -/
theorem scale_bounded (c : ℝ) (H : SimpleProcess F)
    (hH : ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C) :
    ∀ i : Fin (H.scale c).n, ∃ C : ℝ, ∀ ω, |(H.scale c).values i ω| ≤ C := by
  intro i
  obtain ⟨C, hC⟩ := hH i
  exact ⟨|c| * C, fun ω => by
    simp only [scale, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg c)⟩

/-- Scaled process preserves nonneg partition times. -/
theorem scale_nonneg_times (c : ℝ) (H : SimpleProcess F)
    (hH : ∀ i : Fin H.n, 0 ≤ H.times i) :
    ∀ i : Fin (H.scale c).n, 0 ≤ (H.scale c).times i := hH

/-! ## Linear combination of simple process integrals

The key technical result: a linear combination of two simple process
stochastic integrals can be expressed as the stochastic integral of a single
simple process on the common refinement of their partitions.

The proof works by:
1. Refining both partitions to the common refinement (union of time points)
2. Showing that refinement preserves the stochastic integral (telescoping)
3. On the common refinement, combining values pointwise

Since the partition refinement involves sorting and deduplicating `Finset ℝ`
elements and re-indexing through `Fin`, the construction is encapsulated
in this single lemma. -/

/-- Linear combination of two simple process integrals is a simple process integral.

    Given simple processes H₁, H₂ and constants a, b, there exists a simple process
    H on the common refinement whose stochastic integral at any time t equals
    `a * ∫H₁ dW(t) + b * ∫H₂ dW(t)` pointwise.

    The combined process inherits adaptedness, boundedness, and nonneg times
    from H₁ and H₂. -/
theorem exists_linear_simple_integral (H₁ H₂ : SimpleProcess F)
    (W : BrownianMotion Ω μ) (a b : ℝ) :
    ∃ H : SimpleProcess F,
      (∀ t ω, H.stochasticIntegral_at W t ω =
        a * H₁.stochasticIntegral_at W t ω + b * H₂.stochasticIntegral_at W t ω) ∧
      -- Adapted at BM times (if originals are)
      ((∀ i : Fin H₁.n, @Measurable Ω ℝ (W.F.σ_algebra (H₁.times i)) _ (H₁.values i)) →
       (∀ i : Fin H₂.n, @Measurable Ω ℝ (W.F.σ_algebra (H₂.times i)) _ (H₂.values i)) →
        ∀ i : Fin H.n, @Measurable Ω ℝ (W.F.σ_algebra (H.times i)) _ (H.values i)) ∧
      -- Bounded (if originals are)
      ((∀ i : Fin H₁.n, ∃ C : ℝ, ∀ ω, |H₁.values i ω| ≤ C) →
       (∀ i : Fin H₂.n, ∃ C : ℝ, ∀ ω, |H₂.values i ω| ≤ C) →
        ∀ i : Fin H.n, ∃ C : ℝ, ∀ ω, |H.values i ω| ≤ C) ∧
      -- Nonneg times (if originals are)
      ((∀ i : Fin H₁.n, 0 ≤ H₁.times i) → (∀ i : Fin H₂.n, 0 ≤ H₂.times i) →
        ∀ i : Fin H.n, 0 ≤ H.times i) := by
  refine ⟨mergedProcess H₁ H₂ a b,
    fun t ω => mergedProcess_integral_eq H₁ H₂ W a b t ω, ?_, ?_, ?_⟩
  · -- Adaptedness: merged process values are adapted at merged partition times
    intro hH₁ hH₂ i
    -- values i ω = a * H₁.valueAtTime(s) ω + b * H₂.valueAtTime(s) ω
    -- where s = (mergedProcess).times i
    -- Need measurability at W.F.σ_algebra((mergedProcess).times i)
    exact (measurable_const.mul
      (valueAtTime_measurable_filtration H₁ _ hH₁)).add
      (measurable_const.mul
      (valueAtTime_measurable_filtration H₂ _ hH₂))
  · -- Boundedness: merged process values are bounded
    intro hH₁ hH₂ i
    -- values i ω = a * H₁.valueAtTime(s) ω + b * H₂.valueAtTime(s) ω
    obtain ⟨C₁, hC₁⟩ := valueAtTime_bounded H₁ _ hH₁
    obtain ⟨C₂, hC₂⟩ := valueAtTime_bounded H₂ _ hH₂
    exact ⟨|a| * C₁ + |b| * C₂, fun ω => by
      calc |(mergedProcess H₁ H₂ a b).values i ω|
          = |a * H₁.valueAtTime _ ω + b * H₂.valueAtTime _ ω| := rfl
        _ ≤ |a * H₁.valueAtTime _ ω| + |b * H₂.valueAtTime _ ω| := abs_add_le _ _
        _ = |a| * |H₁.valueAtTime _ ω| + |b| * |H₂.valueAtTime _ ω| := by
            rw [abs_mul, abs_mul]
        _ ≤ |a| * C₁ + |b| * C₂ := add_le_add
            (mul_le_mul_of_nonneg_left (hC₁ ω) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left (hC₂ ω) (abs_nonneg b))⟩
  · -- Nonneg times: merged partition times are nonneg
    intro hH₁ hH₂ i
    -- (mergedProcess).times i ∈ mergedFinset H₁ H₂ = partitionFinset H₁ ∪ partitionFinset H₂
    have hmem := mergedProcess_times_mem H₁ H₂ a b i
    simp only [mergedFinset, Finset.mem_union, partitionFinset, Finset.mem_image,
      Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj]; exact hH₁ j
    · rw [← hj]; exact hH₂ j

/-! ## Products on a common refinement -/

/-- The pointwise product of two simple processes on their common refinement. -/
noncomputable def mergedProductProcess (H₁ H₂ : SimpleProcess F) :
    SimpleProcess F where
  n := mergedLen H₁ H₂
  times := fun k =>
    (mergedList H₁ H₂).get (k.cast (mergedList_length H₁ H₂).symm)
  values := fun k ω =>
    let s := (mergedList H₁ H₂).get (k.cast (mergedList_length H₁ H₂).symm)
    H₁.valueAtTime s ω * H₂.valueAtTime s ω
  increasing := by
    intro i j hij
    exact mergedList_strictMono H₁ H₂ (by
      simp only [Fin.lt_def] at hij ⊢
      exact hij)
  adapted := by
    intro i
    exact (measurable_valueAtTime H₁ _).mul (measurable_valueAtTime H₂ _)

/-- Every partition time of the product process belongs to the common
refinement. -/
theorem mergedProductProcess_times_mem (H₁ H₂ : SimpleProcess F)
    (i : Fin (mergedProductProcess H₁ H₂).n) :
    (mergedProductProcess H₁ H₂).times i ∈ mergedFinset H₁ H₂ := by
  have hmem := List.get_mem (mergedList H₁ H₂)
    (i.cast (mergedList_length (F := F) H₁ H₂).symm)
  simpa only [mergedList, Finset.mem_sort] using hmem

/-- Evaluation of the product process is the pointwise product of the
evaluations of its factors. -/
theorem mergedProductProcess_valueAtTime
    (H₁ H₂ : SimpleProcess F) (s : ℝ) (ω : Ω) :
    (mergedProductProcess H₁ H₂).valueAtTime s ω =
      H₁.valueAtTime s ω * H₂.valueAtTime s ω := by
  set M := mergedProductProcess H₁ H₂
  set L := mergedList H₁ H₂
  by_cases h_in : ∃ (k : Fin M.n) (_ : (k : ℕ) + 1 < M.n),
      M.times k ≤ s ∧ s < M.times ⟨(k : ℕ) + 1, ‹_›⟩
  · obtain ⟨k, hk1, hs_lo, hs_hi⟩ := h_in
    rw [valueAtTime_in_interval M hk1 hs_lo hs_hi]
    show H₁.valueAtTime
          (L.get (k.cast (mergedList_length H₁ H₂).symm)) ω *
        H₂.valueAtTime
          (L.get (k.cast (mergedList_length H₁ H₂).symm)) ω =
      H₁.valueAtTime s ω * H₂.valueAtTime s ω
    have hk_lt : (k : ℕ) + 1 < L.length := by
      rw [mergedList_length]
      exact hk1
    have hget : L.get (k.cast (mergedList_length H₁ H₂).symm) =
        L[(k : ℕ)] := by simp [List.get_eq_getElem]
    have ht_k : M.times k = L[(k : ℕ)] := hget
    have ht_k1 : M.times ⟨(k : ℕ) + 1, hk1⟩ = L[(k : ℕ) + 1] := by
      show L.get ((⟨(k : ℕ) + 1, hk1⟩ : Fin M.n).cast
        (mergedList_length H₁ H₂).symm) = L[(k : ℕ) + 1]
      simp [List.get_eq_getElem]
    rw [ht_k] at hs_lo
    rw [ht_k1] at hs_hi
    rw [hget,
      congr_fun (H1_valueAtTime_const_on_merged H₁ H₂ hk_lt hs_lo hs_hi) ω,
      congr_fun (H2_valueAtTime_const_on_merged H₁ H₂ hk_lt hs_lo hs_hi) ω]
  · have hM_zero : M.valueAtTime s ω = 0 := by
      unfold valueAtTime
      simp only [dif_neg h_in]
    have hH₁_zero : H₁.valueAtTime s ω = 0 := by
      unfold valueAtTime
      split
      next h =>
        exfalso
        obtain ⟨j, hj, hj_lo, hj_hi⟩ := h
        exact h_in (original_interval_implies_merged H₁ H₂ 0 0
          (times_mem_merged₁ H₁ H₂ j)
          (times_mem_merged₁ H₁ H₂ ⟨(j : ℕ) + 1, hj⟩) hj_lo hj_hi)
      next => rfl
    rw [hM_zero, hH₁_zero, zero_mul]

/-- The common-refinement product is adapted to the Brownian filtration when
both factors are. -/
theorem mergedProductProcess_adapted_BM
    (H₁ H₂ : SimpleProcess F) (W : BrownianMotion Ω μ)
    (hH₁ : ∀ i : Fin H₁.n,
      @Measurable Ω ℝ (W.F.σ_algebra (H₁.times i)) _ (H₁.values i))
    (hH₂ : ∀ i : Fin H₂.n,
      @Measurable Ω ℝ (W.F.σ_algebra (H₂.times i)) _ (H₂.values i)) :
    ∀ i : Fin (mergedProductProcess H₁ H₂).n,
      @Measurable Ω ℝ
        (W.F.σ_algebra ((mergedProductProcess H₁ H₂).times i)) _
        ((mergedProductProcess H₁ H₂).values i) := by
  intro i
  exact (valueAtTime_measurable_filtration H₁ _ hH₁).mul
    (valueAtTime_measurable_filtration H₂ _ hH₂)

/-- Bounds multiply under the common-refinement product. -/
theorem mergedProductProcess_bounded
    (H₁ H₂ : SimpleProcess F)
    (hH₁ : ∀ i : Fin H₁.n, ∃ C : ℝ, ∀ ω, |H₁.values i ω| ≤ C)
    (hH₂ : ∀ i : Fin H₂.n, ∃ C : ℝ, ∀ ω, |H₂.values i ω| ≤ C) :
    ∀ i : Fin (mergedProductProcess H₁ H₂).n,
      ∃ C : ℝ, ∀ ω, |(mergedProductProcess H₁ H₂).values i ω| ≤ C := by
  intro i
  obtain ⟨C₁, hC₁⟩ := valueAtTime_bounded H₁ _ hH₁
  obtain ⟨C₂, hC₂⟩ := valueAtTime_bounded H₂ _ hH₂
  refine ⟨|C₁| * |C₂|, fun ω => ?_⟩
  change
    |H₁.valueAtTime _ ω * H₂.valueAtTime _ ω| ≤ |C₁| * |C₂|
  rw [abs_mul]
  exact mul_le_mul
    ((hC₁ ω).trans (le_abs_self C₁))
    ((hC₂ ω).trans (le_abs_self C₂))
    (abs_nonneg _) (abs_nonneg _)

/-- Nonnegative partition times are preserved by common refinement. -/
theorem mergedProductProcess_nonneg_times
    (H₁ H₂ : SimpleProcess F)
    (hH₁ : ∀ i : Fin H₁.n, 0 ≤ H₁.times i)
    (hH₂ : ∀ i : Fin H₂.n, 0 ≤ H₂.times i) :
    ∀ i : Fin (mergedProductProcess H₁ H₂).n,
      0 ≤ (mergedProductProcess H₁ H₂).times i := by
  intro i
  have hmem := mergedProductProcess_times_mem H₁ H₂ i
  simp only [mergedFinset, Finset.mem_union, partitionFinset, Finset.mem_image,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [← hj]
    exact hH₁ j
  · rw [← hj]
    exact hH₂ j

/-- The time-indexed stochastic integral of a simple process, regarded only as
an integrator process. -/
noncomputable def stochasticIntegralProcess
    (H : SimpleProcess F) (W : BrownianMotion Ω μ) :
    IntegratorProcess Ω :=
  ⟨fun t => H.stochasticIntegral_at W t⟩

/-- Finite-step stochastic associativity:

`∫ H_s d(∫ K_s dW_s) = ∫ H_s K_s dW_s`.

Both sides are finite sums; the proof refines both partitions to their sorted
union and applies the adjacent-increment identity. -/
theorem mergedProductProcess_stochasticIntegral_at
    (H K : SimpleProcess F) (W : BrownianMotion Ω μ)
    (t : ℝ) (ω : Ω) :
    (mergedProductProcess H K).stochasticIntegral_at W t ω =
      H.integralAgainst (stochasticIntegralProcess K W) t ω := by
  let L := mergedList H K
  have hprod := refinement_preserves_integral
    (mergedProductProcess H K) W t ω
    (mergedFinset H K) (mergedProductProcess_times_mem H K)
  have houter := refinement_preserves_integralAgainst
    H (stochasticIntegralProcess K W) t ω
    (mergedFinset H K) (h1_times_mem_mergedFinset H K)
  rw [hprod, houter]
  change
    (mergedProductProcess H K).refinedSum
        (brownianIntegratorProcess W) t ω L =
      H.refinedSum (stochasticIntegralProcess K W) t ω L
  unfold refinedSum
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k : ℕ) + 1 < L.length
  · simp only [dif_pos hk]
    rw [mergedProductProcess_valueAtTime]
    have hK1 := refinement_preserves_integral K W
      (min (L.get ⟨(k : ℕ) + 1, hk⟩) t) ω
      (mergedFinset H K) (h2_times_mem_mergedFinset H K)
    have hK0 := refinement_preserves_integral K W
      (min (L.get k) t) ω
      (mergedFinset H K) (h2_times_mem_mergedFinset H K)
    change K.stochasticIntegral_at W
        (min (L.get ⟨(k : ℕ) + 1, hk⟩) t) ω =
      K.refinedSum (brownianIntegratorProcess W)
        (min (L.get ⟨(k : ℕ) + 1, hk⟩) t) ω L at hK1
    change K.stochasticIntegral_at W (min (L.get k) t) ω =
      K.refinedSum (brownianIntegratorProcess W)
        (min (L.get k) t) ω L at hK0
    change
      H.valueAtTime (L.get k) ω * K.valueAtTime (L.get k) ω *
          (W.process (min (L.get ⟨(k : ℕ) + 1, hk⟩) t) ω -
           W.process (min (L.get k) t) ω) =
        H.valueAtTime (L.get k) ω *
          (K.stochasticIntegral_at W
              (min (L.get ⟨(k : ℕ) + 1, hk⟩) t) ω -
           K.stochasticIntegral_at W (min (L.get k) t) ω)
    rw [hK1, hK0]
    have hinc := refinedSum_increment_adjacent K
      (brownianIntegratorProcess W) L
      (mergedList_sortedLT H K) (k : ℕ) hk t ω
    simp only [List.get_eq_getElem] at hinc ⊢
    rw [hinc]
    ring
  · simp only [dif_neg hk]

end SimpleProcess

end SPDE
