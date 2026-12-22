import SteinAndFourier.EndpointLine
import SteinAndFourier.SteinInequality

/-!
# Partitions of the integers into intervals

The `ℓ^q (L^p)` decompositions on the circle for arbitrary partitions of `ℤ` into intervals, which may
be infinite and may contain half-lines, with norms and sums in `[0, ∞]`.  A trigonometric polynomial
has finitely many frequencies; hence only finitely many sets of a disjoint family are relevant, and
each of them may be replaced by a bounded interval.  The estimates for partitions are therefore
equivalent, with equal constants, to those for finite families of bounded intervals.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace SteinAndFourier

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

open Classical in
/-- The part `D_J f = ∑_{n ∈ J} f̂(n) e_n` of the trigonometric polynomial `f = trigPoly S c`. -/
noncomputable def freqPart (J : Set ℤ) (S : Finset ℤ) (c : ℤ → X) : ℝ → X :=
  trigPoly (S.filter (· ∈ J)) c

/-- The norm in `L^p` of the circle, with values in `[0, ∞]`. -/
noncomputable def circleNorm (p : ℝ) (f : ℝ → X) : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal p) circ

/-- Interval partitions of `ℤ`: partitions into nonempty order-connected sets.  Half-lines, `ℤ` itself
and infinite partitions are admitted. -/
def IsIntervalPartition (𝓘 : Set (Set ℤ)) : Prop :=
  Setoid.IsPartition 𝓘 ∧ ∀ J ∈ 𝓘, J.OrdConnected

/-- The lower `ℓ^q (L^p)` decomposition with constant `L` for all interval partitions of `ℤ`. -/
def LowerPartition (q p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (L : ℝ) : Prop :=
  ∀ 𝓘 : Set (Set ℤ), IsIntervalPartition 𝓘 → ∀ (S : Finset ℤ) (c : ℤ → X),
    (∑' J : 𝓘, circleNorm p (freqPart J S c) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal L * circleNorm p (trigPoly S c)

/-- The upper `ℓ^q (L^p)` decomposition with constant `U` for all interval partitions of `ℤ`. -/
def UpperPartition (q p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (U : ℝ) : Prop :=
  ∀ 𝓘 : Set (Set ℤ), IsIntervalPartition 𝓘 → ∀ (S : Finset ℤ) (c : ℤ → X),
    circleNorm p (trigPoly S c) ≤
      ENNReal.ofReal U * (∑' J : 𝓘, circleNorm p (freqPart J S c) ^ q) ^ (1 / q)

theorem circleNorm_rpow {q p : ℝ} (hp : 0 < p) (hq : 0 < q) {f : ℝ → X} (hf : Continuous f) :
    circleNorm p f ^ q = ENNReal.ofReal (circlePow p f ^ (q / p)) := by
  have hm : MemLp f (ENNReal.ofReal p) circ := by
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht => hC t (Set.Ioc_subset_Icc_self ht))
  have h0 : 0 ≤ ∫ t, ‖f t‖ ^ p ∂circ := integral_nonneg fun t => by positivity
  rw [circleNorm, eLpNorm_eq_ofReal hp hm, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
    ← Real.rpow_mul h0, one_div_mul_eq_div]
  rfl

theorem freqPart_eq_zero {J : Set ℤ} {S : Finset ℤ} (h : ∀ n ∈ S, n ∉ J) (c : ℤ → X) :
    freqPart J S c = 0 := by
  classical
  funext t
  simp [freqPart, trigPoly, filter_eq_empty_iff.mpr h]

theorem circleNorm_zero (p : ℝ) : circleNorm p (0 : ℝ → X) = 0 := by simp [circleNorm]

/-- On a finite set of frequencies an interval of integers may be replaced by a bounded one which is
contained in it. -/
theorem exists_Ico_of_ordConnected {J : Set ℤ} (hJ : J.OrdConnected) (S : Finset ℤ) (c : ℤ → X) :
    ∃ a b : ℤ, (∀ n ∈ Ico a b, n ∈ J) ∧ (∀ n ∈ S, n ∈ J → n ∈ Ico a b) ∧
      freqPart J S c = trigPoly (S ∩ Ico a b) c := by
  classical
  suffices h : ∃ a b : ℤ, (∀ n ∈ Ico a b, n ∈ J) ∧ ∀ n ∈ S, n ∈ J → n ∈ Ico a b by
    obtain ⟨a, b, h1, h2⟩ := h
    refine ⟨a, b, h1, h2, ?_⟩
    have : S.filter (· ∈ J) = S ∩ Ico a b := by
      ext n
      simp only [mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.1, h2 n h.1 h.2⟩, fun h => ⟨h.1, h1 n h.2⟩⟩
    rw [freqPart, this]
  rcases (S.filter (· ∈ J)).eq_empty_or_nonempty with h | h
  · exact ⟨0, 0, by simp, fun n hn hnJ => absurd hnJ (filter_eq_empty_iff.mp h hn)⟩
  · refine ⟨(S.filter (· ∈ J)).min' h, (S.filter (· ∈ J)).max' h + 1, fun n hn => ?_,
      fun n hn hnJ => ?_⟩
    · rw [mem_Ico, Int.lt_add_one_iff] at hn
      exact hJ.out (mem_filter.mp (min'_mem _ h)).2 (mem_filter.mp (max'_mem _ h)).2 hn
    · have hm : n ∈ S.filter (· ∈ J) := mem_filter.mpr ⟨hn, hnJ⟩
      rw [mem_Ico, Int.lt_add_one_iff]
      exact ⟨min'_le _ _ hm, le_max' _ _ hm⟩

/-- A disjoint family of intervals with any index type, seen through finitely many frequencies, is a
finite disjoint family of bounded intervals. -/
theorem exists_finite_family {κ : Type*} {J : κ → Set ℤ} (hJ : ∀ k, (J k).OrdConnected)
    (hd : Pairwise fun k l => Disjoint (J k) (J l)) (S : Finset ℤ) (c : ℤ → X) :
    ∃ (N : ℕ) (a b : Fin N → ℤ), (∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) ∧
      (∀ n ∈ S, ∀ k, n ∈ J k → ∃ i, n ∈ Ico (a i) (b i)) ∧
      ∀ F : (ℝ → X) → ℝ≥0∞, F 0 = 0 →
        ∑' k, F (freqPart (J k) S c) = ∑ i, F (trigPoly (S ∩ Ico (a i) (b i)) c) := by
  classical
  choose a b h1 h2 h3 using fun k => exists_Ico_of_ordConnected (hJ k) S c
  have hfin : {k | ∃ n ∈ S, n ∈ J k}.Finite := by
    have : {k | ∃ n ∈ S, n ∈ J k} = ⋃ n ∈ (S : Set ℤ), {k | n ∈ J k} := by ext k; simp
    rw [this]
    refine S.finite_toSet.biUnion fun n _ => Set.Subsingleton.finite fun k hk l hl => ?_
    by_contra hkl
    exact Set.disjoint_left.mp (hd hkl) hk hl
  let T := hfin.toFinset
  let e := T.equivFin.symm
  refine ⟨T.card, fun i => a (e i), fun i => b (e i), fun i j hij => ?_, fun n hn k hk => ?_,
    fun F hF => ?_⟩
  · have hne : (e i : κ) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
    exact Finset.disjoint_left.mpr fun n hi hj =>
      Set.disjoint_left.mp (hd hne) (h1 _ n hi) (h1 _ n hj)
  · have hkT : k ∈ T := hfin.mem_toFinset.mpr ⟨n, hn, hk⟩
    refine ⟨e.symm ⟨k, hkT⟩, ?_⟩
    simpa using h2 k n hn hk
  · rw [tsum_eq_sum (s := T) fun k hk => ?_]
    · simp only [← h3]
      rw [← sum_coe_sort T, ← e.sum_comp]
    · rw [freqPart_eq_zero (fun n hn hnJ => hk (hfin.mem_toFinset.mpr ⟨n, hn, hnJ⟩)), hF]

section general

variable {q p : ℝ}

/-- The lower estimate for disjoint families of intervals of integers with any index type. -/
theorem LowerCircle.tsum_le {L : ℝ} (h : LowerCircle q p X L) (hL : 0 ≤ L) (hp : 0 < p) (hq : 0 < q)
    {κ : Type*} {J : κ → Set ℤ} (hJ : ∀ k, (J k).OrdConnected)
    (hd : Pairwise fun k l => Disjoint (J k) (J l)) (S : Finset ℤ) (c : ℤ → X) :
    (∑' k, circleNorm p (freqPart (J k) S c) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal L * circleNorm p (trigPoly S c) := by
  obtain ⟨N, a, b, h1, -, h3⟩ := exists_finite_family hJ hd S c
  have h0 : ∀ f : ℝ → X, 0 ≤ circlePow p f := fun f => integral_nonneg fun t => by positivity
  rw [one_div, ENNReal.rpow_inv_le_iff hq, h3 (fun f => circleNorm p f ^ q)
    (by simp only [circleNorm_zero, ENNReal.zero_rpow_of_pos hq]), ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.ofReal_rpow_of_nonneg hL hq.le, circleNorm_rpow hp hq (continuous_trigPoly S c),
    ← ENNReal.ofReal_mul (by positivity)]
  simp only [circleNorm_rpow hp hq (continuous_trigPoly _ c)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (h0 _) _]
  exact ENNReal.ofReal_le_ofReal (h N a b h1 S c)

/-- The upper estimate for disjoint families of intervals of integers, with any index type, whose union
contains all frequencies. -/
theorem UpperCircle.le_tsum {U : ℝ} (h : UpperCircle q p X U) (hU : 0 ≤ U) (hp : 0 < p) (hq : 0 < q)
    {κ : Type*} {J : κ → Set ℤ} (hJ : ∀ k, (J k).OrdConnected)
    (hd : Pairwise fun k l => Disjoint (J k) (J l)) (S : Finset ℤ) (hS : ∀ n ∈ S, ∃ k, n ∈ J k)
    (c : ℤ → X) :
    circleNorm p (trigPoly S c) ≤
      ENNReal.ofReal U * (∑' k, circleNorm p (freqPart (J k) S c) ^ q) ^ (1 / q) := by
  obtain ⟨N, a, b, h1, h2, h3⟩ := exists_finite_family hJ hd S c
  have h0 : ∀ f : ℝ → X, 0 ≤ circlePow p f := fun f => integral_nonneg fun t => by positivity
  rw [← ENNReal.rpow_le_rpow_iff hq, h3 (fun f => circleNorm p f ^ q)
    (by simp only [circleNorm_zero, ENNReal.zero_rpow_of_pos hq]), ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.ofReal_rpow_of_nonneg hU hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one, circleNorm_rpow hp hq (continuous_trigPoly S c)]
  simp only [circleNorm_rpow hp hq (continuous_trigPoly _ c)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (h0 _) _,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (h N a b h1 S c fun n hn => (hS n hn).elim fun k hk => h2 n hn k hk)

/-- Finitely many disjoint bounded intervals are completed to an interval partition of `ℤ` by the
points outside their union.  Sums over the partition reduce to sums over the family and over those
points. -/
theorem exists_partition_of_family {N : ℕ} {a b : Fin N → ℤ}
    (hd : ∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) (S : Finset ℤ) (c : ℤ → X) :
    ∃ 𝓘 : Set (Set ℤ), IsIntervalPartition 𝓘 ∧ ∀ F : (ℝ → X) → ℝ≥0∞, F 0 = 0 →
      ∑ i, F (trigPoly (S ∩ Ico (a i) (b i)) c) ≤ ∑' J : 𝓘, F (freqPart J S c) ∧
      ((∀ n ∈ S, ∃ i, n ∈ Ico (a i) (b i)) →
        ∑' J : 𝓘, F (freqPart J S c) ≤ ∑ i, F (trigPoly (S ∩ Ico (a i) (b i)) c)) := by
  classical
  let P : Set ℤ := {n | ∀ i, n ∉ Ico (a i) (b i)}
  let A : Set (Set ℤ) := {J | ∃ i, J = Set.Ico (a i) (b i) ∧ J.Nonempty}
  let B : Set (Set ℤ) := {J | ∃ n ∈ P, J = {n}}
  have hfp : ∀ i, freqPart (Set.Ico (a i) (b i)) S c = trigPoly (S ∩ Ico (a i) (b i)) c := fun i => by
    unfold freqPart
    congr 1
    ext n
    simp
  -- the index of a nonempty interval of the family is determined by the interval
  have huniq : ∀ i j n, n ∈ Ico (a i) (b i) → n ∈ Ico (a j) (b j) → i = j := fun i j n hi hj => by
    by_contra hij
    exact Finset.disjoint_left.mp (hd i j hij) hi hj
  have hpart : IsIntervalPartition (A ∪ B) := by
    refine ⟨⟨?_, fun n => ?_⟩, ?_⟩
    · rintro (⟨i, -, h⟩ | ⟨n, -, h⟩)
      · exact Set.not_nonempty_empty h
      · exact (Set.singleton_nonempty n).ne_empty h.symm
    · by_cases hn : n ∈ P
      · refine ⟨{n}, ⟨Or.inr ⟨n, hn, rfl⟩, rfl⟩, ?_⟩
        rintro J ⟨⟨i, rfl, -⟩ | ⟨m, -, rfl⟩, hnJ⟩
        · exact absurd (by simpa using hnJ) (hn i)
        · rw [Set.mem_singleton_iff.mp hnJ]
      · obtain ⟨i, hi⟩ : ∃ i, n ∈ Ico (a i) (b i) := by simpa [P] using hn
        have hi' : n ∈ Set.Ico (a i) (b i) := by simpa using hi
        refine ⟨Set.Ico (a i) (b i), ⟨Or.inl ⟨i, rfl, ⟨n, hi'⟩⟩, hi'⟩, ?_⟩
        rintro J ⟨⟨j, rfl, -⟩ | ⟨m, hm, rfl⟩, hnJ⟩
        · rw [huniq j i n (by simpa using hnJ) hi]
        · rw [Set.mem_singleton_iff.mp hnJ] at hi
          exact absurd hi (hm i)
    · rintro J (⟨i, rfl, -⟩ | ⟨n, -, rfl⟩)
      · exact Set.ordConnected_Ico
      · exact Set.ordConnected_singleton
  refine ⟨A ∪ B, hpart, fun F hF => ?_⟩
  let R : Finset (Fin N) := univ.filter fun i => (Set.Ico (a i) (b i)).Nonempty
  let g : R → (A ∪ B : Set (Set ℤ)) := fun i =>
    ⟨Set.Ico (a i) (b i), Or.inl ⟨i, rfl, (mem_filter.mp i.2).2⟩⟩
  have hg : Function.Injective g := fun i j hij => by
    obtain ⟨n, hn⟩ := (mem_filter.mp i.2).2
    have h : Set.Ico (a i) (b i) = Set.Ico (a j) (b j) := congrArg Subtype.val hij
    exact Subtype.ext (huniq i j n (by simpa using hn) (by rw [h] at hn; simpa using hn))
  have hR : ∑ i, F (trigPoly (S ∩ Ico (a i) (b i)) c) = ∑' i : R, F (freqPart (g i) S c) := by
    rw [tsum_fintype]
    simp only [g, hfp]
    rw [sum_coe_sort R fun i => F (trigPoly (S ∩ Ico (a i) (b i)) c)]
    refine (sum_subset (filter_subset _ _) fun i _ hi => ?_).symm
    rw [← hfp, freqPart_eq_zero (fun n _ hn => hi (mem_filter.mpr ⟨mem_univ i, n, hn⟩)), hF]
  refine ⟨?_, fun hS => ?_⟩
  · rw [hR]
    exact tsum_comp_le_tsum_of_injective hg fun J => F (freqPart J S c)
  · rw [hR]
    refine (hg.tsum_eq (f := fun J : (A ∪ B : Set (Set ℤ)) => F (freqPart J S c)) ?_).ge
    rintro ⟨J, ⟨i, rfl, hi⟩ | ⟨n, hn, rfl⟩⟩ hJ
    · exact ⟨⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩, rfl⟩
    · refine absurd ?_ hJ
      change F (freqPart {n} S c) = 0
      rw [freqPart_eq_zero (fun m hm hmn => ?_), hF]
      obtain ⟨i, hi⟩ := hS m hm
      rw [Set.mem_singleton_iff.mp hmn] at hi
      exact hn i hi

/-- **Lower decompositions: partitions and finite families.**  The lower estimate for all interval
partitions of `ℤ` is equivalent, with the same constant, to that for finite families of bounded
intervals. -/
theorem lowerPartition_iff_lowerCircle {L : ℝ} (hL : 0 ≤ L) (hp : 0 < p) (hq : 0 < q) :
    LowerPartition q p X L ↔ LowerCircle q p X L := by
  have h0 : ∀ f : ℝ → X, 0 ≤ circlePow p f := fun f => integral_nonneg fun t => by positivity
  refine ⟨fun h N a b hd S c => ?_, fun h 𝓘 h𝓘 S c => ?_⟩
  · obtain ⟨𝓘, h𝓘, hF⟩ := exists_partition_of_family hd S c
    have h1 := (hF (fun f => circleNorm p f ^ q)
      (by simp only [circleNorm_zero, ENNReal.zero_rpow_of_pos hq])).1
    have h2 := h 𝓘 h𝓘 S c
    rw [one_div, ENNReal.rpow_inv_le_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ENNReal.ofReal_rpow_of_nonneg hL hq.le, circleNorm_rpow hp hq (continuous_trigPoly S c),
      ← ENNReal.ofReal_mul (by positivity)] at h2
    have h3 := h1.trans h2
    simp only [circleNorm_rpow hp hq (continuous_trigPoly _ c)] at h3
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (h0 _) _] at h3
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (Real.rpow_nonneg (h0 _) _))).mp h3
  · refine h.tsum_le hL hp hq (J := fun J : 𝓘 => (J : Set ℤ)) (fun J => h𝓘.2 J J.2) ?_ S c
    exact fun J J' hne => h𝓘.1.pairwiseDisjoint J.2 J'.2 fun h => hne (Subtype.ext h)

/-- **Upper decompositions: partitions and finite families.** -/
theorem upperPartition_iff_upperCircle {U : ℝ} (hU : 0 ≤ U) (hp : 0 < p) (hq : 0 < q) :
    UpperPartition q p X U ↔ UpperCircle q p X U := by
  have h0 : ∀ f : ℝ → X, 0 ≤ circlePow p f := fun f => integral_nonneg fun t => by positivity
  refine ⟨fun h N a b hd S c hS => ?_, fun h 𝓘 h𝓘 S c => ?_⟩
  · obtain ⟨𝓘, h𝓘, hF⟩ := exists_partition_of_family hd S c
    have h1 := (hF (fun f => circleNorm p f ^ q)
      (by simp only [circleNorm_zero, ENNReal.zero_rpow_of_pos hq])).2 hS
    have h2 := ENNReal.rpow_le_rpow (h 𝓘 h𝓘 S c) hq.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg hU hq.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
      circleNorm_rpow hp hq (continuous_trigPoly S c)] at h2
    have h3 := h2.trans (mul_le_mul_right h1 _)
    simp only [circleNorm_rpow hp hq (continuous_trigPoly _ c)] at h3
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (h0 _) _,
      ← ENNReal.ofReal_mul (by positivity)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (sum_nonneg fun i _ => Real.rpow_nonneg (h0 _) _))).mp h3
  · refine h.le_tsum hU hp hq (J := fun J : 𝓘 => (J : Set ℤ)) (fun J => h𝓘.2 J J.2) ?_ S
      (fun n _ => ?_) c
    · exact fun J J' hne => h𝓘.1.pairwiseDisjoint J.2 J'.2 fun h => hne (Subtype.ext h)
    · obtain ⟨J, ⟨hJ, hn⟩, -⟩ := h𝓘.1.2 n
      exact ⟨⟨J, hJ⟩, hn⟩

/-- The lower estimate for all interval partitions of `ℤ` is equivalent, with the same constant, to the
lower estimate on the line for finite families of bounded intervals. -/
theorem lowerLine_iff_lowerPartition [CompleteSpace X] {L : ℝ} (hL : 0 ≤ L) (hp : 1 < p) (hq : 0 < q) :
    LowerLine q p X L ↔ LowerPartition q p X L :=
  (lowerLine_iff_lowerCircle hp hq L).trans
    (lowerPartition_iff_lowerCircle hL (zero_lt_one.trans hp) hq).symm

theorem upperLine_iff_upperPartition [CompleteSpace X] {U : ℝ} (hU : 0 ≤ U) (hp : 1 < p) (hq : 0 < q) :
    UpperLine q p X U ↔ UpperPartition q p X U :=
  (upperLine_iff_upperCircle hp hq U).trans
    (upperPartition_iff_upperCircle hU (zero_lt_one.trans hp) hq).symm

end general

section endpoint

variable {p : ℝ}

/-- **The lower endpoint decomposition for partitions.**  For `1 < p < 2` the scalar field has lower
`ℓ^{p'} (L^p)` decompositions over all partitions of `ℤ` into intervals, `p' = p / (p - 1)`. -/
theorem lowerPartition_endpoint (hp1 : 1 < p) (hp : p < 2) :
    LowerPartition (p / (p - 1)) p ℂ (endpointConst p) :=
  (lowerPartition_iff_lowerCircle (endpointConst_nonneg hp1 hp) (zero_lt_one.trans hp1)
    (div_pos (by linarith) (by linarith))).mpr (lowerCircle_endpoint hp1 hp)

/-- **The upper endpoint decomposition for partitions.**  For `1 < p < 2` the scalar field has upper
`ℓ^p (L^{p'})` decompositions over all partitions of `ℤ` into intervals. -/
theorem upperPartition_endpoint (hp1 : 1 < p) (hp : p < 2) :
    UpperPartition p (p / (p - 1)) ℂ (endpointConst p) :=
  (upperPartition_iff_upperCircle (endpointConst_nonneg hp1 hp)
    (div_pos (by linarith) (by linarith)) (zero_lt_one.trans hp1)).mpr (upperCircle_endpoint hp1 hp)

/-- The lower endpoint estimate for a disjoint family of intervals of integers with any index type.
Some of the sets may be empty or unbounded, and they need not cover `ℤ`. -/
theorem lowerCircle_endpoint_anyPartition (hp1 : 1 < p) (hp : p < 2) {κ : Type*} {J : κ → Set ℤ}
    (hJ : ∀ k, (J k).OrdConnected) (hd : Pairwise fun k l => Disjoint (J k) (J l)) (S : Finset ℤ)
    (c : ℤ → ℂ) :
    (∑' k, circleNorm p (freqPart (J k) S c) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      ENNReal.ofReal (endpointConst p) * circleNorm p (trigPoly S c) :=
  (lowerCircle_endpoint hp1 hp).tsum_le (endpointConst_nonneg hp1 hp) (zero_lt_one.trans hp1)
    (div_pos (by linarith) (by linarith)) hJ hd S c

/-- The upper endpoint estimate for a disjoint family of intervals of integers, with any index type,
whose union contains the frequencies of the polynomial. -/
theorem upperCircle_endpoint_anyPartition (hp1 : 1 < p) (hp : p < 2) {κ : Type*} {J : κ → Set ℤ}
    (hJ : ∀ k, (J k).OrdConnected) (hd : Pairwise fun k l => Disjoint (J k) (J l)) (S : Finset ℤ)
    (hS : ∀ n ∈ S, ∃ k, n ∈ J k) (c : ℤ → ℂ) :
    circleNorm (p / (p - 1)) (trigPoly S c) ≤ ENNReal.ofReal (endpointConst p) *
      (∑' k, circleNorm (p / (p - 1)) (freqPart (J k) S c) ^ p) ^ (1 / p) :=
  (upperCircle_endpoint hp1 hp).le_tsum (endpointConst_nonneg hp1 hp)
    (div_pos (by linarith) (by linarith)) (zero_lt_one.trans hp1) hJ hd S hS c

end endpoint

end SteinAndFourier
