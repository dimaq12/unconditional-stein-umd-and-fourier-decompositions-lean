import SteinAndFourier.Decompositions

/-!
# The endpoint estimates for scalar functions

For `1 < p < 2` with conjugate exponent `p'` the lower `ℓ^{p'} (L^p)` decomposition holds for scalar
functions on the circle, with an explicit constant; by duality the upper `ℓ^{p'} (L^p)` decomposition
holds for `2 < p < ∞`. The proof combines the uniform weak type `(1, 1)` estimate, Bessel's inequality for
disjoint sets of frequencies, and a truncation whose level is chosen separately for each interval.
-/

open Finset MeasureTheory
open scoped Real

namespace SteinAndFourier

/-! ### Orthogonality -/

theorem integral_expi_int (n : ℤ) : ∫ s, expi (n * s) ∂circ = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [expi_zero]
  · have hc : (2 * π * n * Complex.I : ℂ) ≠ 0 := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast h
      simp [Real.pi_ne_zero, this]
    have h1 := integral_exp_mul_complex (a := 0) (b := 1) hc
    have h2 : ∫ s, expi (n * s) ∂circ = ∫ s in (0 : ℝ)..1, Complex.exp (2 * π * n * Complex.I * s) := by
      rw [intervalIntegral.integral_of_le zero_le_one, circ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simp only [expi]
      congr 1
      push_cast
      ring
    rw [h2, h1]
    have h3 : Complex.exp (2 * π * n * Complex.I * (1 : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    rw [h3]
    simp

theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
    Integrable f circ := hf.integrableOn_Ioc

/-- Parseval's formula for trigonometric polynomials. -/
theorem integral_trigPoly_mul_conj (S : Finset ℤ) (c d : ℤ → ℂ) :
    ∫ t, trigPoly S c t * (starRingEnd ℂ) (trigPoly S d t) ∂circ =
      ∑ n ∈ S, c n * (starRingEnd ℂ) (d n) := by
  have h1 : ∀ t, trigPoly S c t * (starRingEnd ℂ) (trigPoly S d t) =
      ∑ n ∈ S, ∑ m ∈ S, c n * (starRingEnd ℂ) (d m) * expi ((n - m : ℤ) * t) := by
    intro t
    simp only [trigPoly, map_sum, sum_mul_sum, smul_eq_mul, map_mul, conj_expi]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    have : expi ((n - m : ℤ) * t) = expi (n * t) * expi (-(m * t)) := by
      rw [← expi_add]; congr 1; push_cast; ring
    rw [this]
    ring
  have hi : ∀ (z : ℂ) (k : ℤ), Integrable (fun t : ℝ => z * expi (k * t)) circ := fun z k =>
    integrable_of_continuous (continuous_const.mul
      (continuous_expi.comp (continuous_const.mul continuous_id)))
  simp only [h1]
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hi _ _]
  refine sum_congr rfl fun n hn => ?_
  rw [integral_finsetSum _ fun m _ => hi _ _]
  simp only [integral_const_mul, integral_expi_int, sub_eq_zero]
  rw [sum_eq_single n]
  · simp
  · intro m _ hm
    simp [hm.symm]
  · exact fun h => absurd hn h

theorem mul_conj_re (z : ℂ) : (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem integral_norm_sq_trigPoly (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ t, ‖trigPoly S c t‖ ^ 2 ∂circ = ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have h1 := congrArg Complex.re (integral_trigPoly_mul_conj S c c)
  have hc := continuous_trigPoly S c
  have hi : Integrable (fun t => trigPoly S c t * (starRingEnd ℂ) (trigPoly S c t)) circ :=
    integrable_of_continuous (hc.mul (Complex.continuous_conj.comp hc))
  have h2 := Complex.reCLM.integral_comp_comm hi
  simp only [Complex.reCLM_apply] at h2
  rw [← h2, Complex.re_sum] at h1
  simpa only [mul_conj_re] using h1

theorem specSum_eq_trigPoly (S : Finset ℤ) (g : ℝ → ℂ) : specSum S g = trigPoly S (coef g) := by
  funext t
  simp only [specSum, trigPoly, smul_eq_mul]
  exact sum_congr rfl fun n _ => mul_comm _ _

/-- The pairing of an integrable function with a trigonometric polynomial. -/
theorem integral_mul_conj_trigPoly {g : ℝ → ℂ} (hg : Integrable g circ) (S : Finset ℤ) (d : ℤ → ℂ) :
    ∫ t, g t * (starRingEnd ℂ) (trigPoly S d t) ∂circ = ∑ n ∈ S, coef g n * (starRingEnd ℂ) (d n) := by
  have h1 : ∀ t, g t * (starRingEnd ℂ) (trigPoly S d t) =
      ∑ n ∈ S, g t * expi (-n * t) * (starRingEnd ℂ) (d n) := by
    intro t
    simp only [trigPoly, map_sum, mul_sum, smul_eq_mul, map_mul, conj_expi]
    refine sum_congr rfl fun n _ => ?_
    rw [neg_mul]
    ring
  simp only [h1]
  rw [integral_finsetSum _ fun n _ => (integrable_mul_expi hg _).mul_const _]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_mul_const, coef]
  simp only [neg_mul]

/-- Bessel's inequality for bounded measurable functions. -/
theorem bessel {g : ℝ → ℂ} (hg : Measurable g) {M : ℝ} (hM : ∀ t, ‖g t‖ ≤ M) (S : Finset ℤ) :
    ∑ n ∈ S, ‖coef g n‖ ^ 2 ≤ ∫ t, ‖g t‖ ^ 2 ∂circ := by
  have hgi : Integrable g circ := Integrable.of_bound hg.aestronglyMeasurable M
    (Filter.Eventually.of_forall hM)
  have hg2 : Integrable (fun t => ‖g t‖ ^ 2) circ :=
    Integrable.of_bound (hg.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        exact hM t)
  set P := trigPoly S (coef g) with hP
  have hPc : Continuous P := continuous_trigPoly _ _
  have hP2 : Integrable (fun t => ‖P t‖ ^ 2) circ := integrable_of_continuous (hPc.norm.pow 2)
  have hgP : Integrable (fun t => g t * (starRingEnd ℂ) (P t)) circ := by
    refine hgi.mul_bdd (c := ∑ n ∈ S, ‖coef g n‖)
      (Complex.continuous_conj.comp hPc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    change ‖(starRingEnd ℂ) (P t)‖ ≤ _
    rw [RCLike.norm_conj]
    exact norm_trigPoly_le _ _ t
  have h1 : ∫ t, (g t * (starRingEnd ℂ) (P t)).re ∂circ = ∑ n ∈ S, ‖coef g n‖ ^ 2 := by
    have h2 := Complex.reCLM.integral_comp_comm hgP
    simp only [Complex.reCLM_apply] at h2
    rw [h2, integral_mul_conj_trigPoly hgi, Complex.re_sum]
    exact sum_congr rfl fun n _ => mul_conj_re _
  have h3 : ∫ t, ‖P t‖ ^ 2 ∂circ = ∑ n ∈ S, ‖coef g n‖ ^ 2 := integral_norm_sq_trigPoly _ _
  have h4 : 0 ≤ ∫ t, ((‖g t‖ ^ 2 + ‖P t‖ ^ 2) - 2 * (g t * (starRingEnd ℂ) (P t)).re) ∂circ := by
    refine integral_nonneg fun t => ?_
    have h5 : ‖g t - P t‖ ^ 2 = (‖g t‖ ^ 2 + ‖P t‖ ^ 2) - 2 * (g t * (starRingEnd ℂ) (P t)).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    simp only [Pi.zero_apply]
    rw [← h5]
    positivity
  have i1 : Integrable (fun t => ‖g t‖ ^ 2 + ‖P t‖ ^ 2) circ := hg2.add hP2
  have i2 : Integrable (fun t => 2 * (g t * (starRingEnd ℂ) (P t)).re) circ := hgP.re.const_mul 2
  rw [integral_sub i1 i2, integral_add hg2 hP2, integral_const_mul, h3] at h4
  have h7 : ∫ t, (g t * (starRingEnd ℂ) (P t)).re ∂circ = ∑ n ∈ S, ‖coef g n‖ ^ 2 := h1
  linarith

/-! ### Truncation -/

/-- The part of a function below the level `σ`. -/
noncomputable def lowPart (σ : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ := if ‖g t‖ ≤ σ then g t else 0

/-- The part of a function above the level `σ`. -/
noncomputable def highPart (σ : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ := if σ < ‖g t‖ then g t else 0

theorem low_add_high (σ : ℝ) (g : ℝ → ℂ) (t : ℝ) : g t = lowPart σ g t + highPart σ g t := by
  unfold lowPart highPart
  by_cases h : ‖g t‖ ≤ σ
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

section truncation
variable {g : ℝ → ℂ} (hg : Measurable g) {M : ℝ} (hM : ∀ t, ‖g t‖ ≤ M)
include hg

theorem measurable_lowPart (σ : ℝ) : Measurable (lowPart σ g) :=
  Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const

theorem measurable_highPart (σ : ℝ) : Measurable (highPart σ g) :=
  Measurable.ite (measurableSet_lt measurable_const hg.norm) hg measurable_const

include hM

theorem norm_lowPart_le (σ : ℝ) (t : ℝ) : ‖lowPart σ g t‖ ≤ M := by
  unfold lowPart
  split_ifs
  · exact hM t
  · simpa using (norm_nonneg _).trans (hM t)

theorem norm_highPart_le (σ : ℝ) (t : ℝ) : ‖highPart σ g t‖ ≤ M := by
  unfold highPart
  split_ifs
  · exact hM t
  · simpa using (norm_nonneg _).trans (hM t)

theorem integrable_lowPart (σ : ℝ) : Integrable (lowPart σ g) circ :=
  Integrable.of_bound (measurable_lowPart hg σ).aestronglyMeasurable M
    (Filter.Eventually.of_forall (norm_lowPart_le hg hM σ))

theorem integrable_highPart (σ : ℝ) : Integrable (highPart σ g) circ :=
  Integrable.of_bound (measurable_highPart hg σ).aestronglyMeasurable M
    (Filter.Eventually.of_forall (norm_highPart_le hg hM σ))

theorem specSum_split (S : Finset ℤ) (σ t : ℝ) :
    specSum S g t = specSum S (lowPart σ g) t + specSum S (highPart σ g) t := by
  simp only [specSum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  have h1 : coef g n = coef (lowPart σ g) n + coef (highPart σ g) n := by
    simp only [coef]
    have i1 := integrable_mul_expi (integrable_lowPart hg hM σ) (-n)
    have i2 := integrable_mul_expi (integrable_highPart hg hM σ) (-n)
    simp only [neg_mul] at i1 i2
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only
    rw [low_add_high σ g s]
    ring
  rw [h1]
  ring

/-- The distribution of a partial sum above the level `a σ`. -/
theorem distribution_le (a₁ b₁ : ℤ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    circ {t | σ < ‖specSum (Ico a₁ b₁) g t‖ / a} ≤
      ENNReal.ofReal (128 / (a * σ) * ∫ t, ‖highPart σ g t‖ ∂circ) +
      ENNReal.ofReal (4 / (a * σ) ^ 2 * ∑ n ∈ Ico a₁ b₁, ‖coef (lowPart σ g) n‖ ^ 2) := by
  set I := Ico a₁ b₁
  have hl : 0 < a * σ / 2 := by positivity
  have h1 := weak_specSum (integrable_highPart hg hM σ) a₁ b₁ hl
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := circ)
    (f := fun t => ‖specSum I (lowPart σ g) t‖ ^ 2) (Filter.Eventually.of_forall fun t => by positivity)
    (by
      rw [specSum_eq_trigPoly]
      exact integrable_of_continuous ((continuous_trigPoly _ _).norm.pow 2)) ((a * σ / 2) ^ 2)
  have h3 : ∫ t, ‖specSum I (lowPart σ g) t‖ ^ 2 ∂circ = ∑ n ∈ I, ‖coef (lowPart σ g) n‖ ^ 2 := by
    rw [specSum_eq_trigPoly]
    exact integral_norm_sq_trigPoly _ _
  rw [h3] at h2
  have hsub : {t | σ < ‖specSum I g t‖ / a} ⊆ {t | a * σ / 2 ≤ ‖specSum I (highPart σ g) t‖} ∪
      {t | (a * σ / 2) ^ 2 ≤ ‖specSum I (lowPart σ g) t‖ ^ 2} := by
    intro t ht
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
    have h4 : σ < ‖specSum I g t‖ / a := ht
    rw [lt_div_iff₀ ha, specSum_split hg hM I σ t] at h4
    have h5 := norm_add_le (specSum I (lowPart σ g) t) (specSum I (highPart σ g) t)
    have h6 := lt_of_pow_lt_pow_left₀ 2 hl.le hc.2
    linarith [hc.1]
  have h7 : circ.real {t | σ < ‖specSum I g t‖ / a} ≤ 128 / (a * σ) * ∫ t, ‖highPart σ g t‖ ∂circ +
      4 / (a * σ) ^ 2 * ∑ n ∈ I, ‖coef (lowPart σ g) n‖ ^ 2 := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
    · calc _ = 2 / (a * σ) * (a * σ / 2 * circ.real {t | a * σ / 2 ≤ ‖specSum I (highPart σ g) t‖}) := by
            field_simp
        _ ≤ 2 / (a * σ) * (64 * ∫ t, ‖highPart σ g t‖ ∂circ) := by gcongr
        _ = _ := by ring
    · calc _ = 4 / (a * σ) ^ 2 * ((a * σ / 2) ^ 2 *
            circ.real {t | (a * σ / 2) ^ 2 ≤ ‖specSum I (lowPart σ g) t‖ ^ 2}) := by
            have h10 : 4 / (a * σ) ^ 2 * (a * σ / 2) ^ 2 = 1 := by field_simp; norm_num
            rw [← mul_assoc, h10, one_mul]
        _ ≤ _ := by gcongr
  have h8 : 0 ≤ ∫ t, ‖highPart σ g t‖ ∂circ := integral_nonneg fun t => norm_nonneg _
  have h9 : 0 ≤ ∑ n ∈ I, ‖coef (lowPart σ g) n‖ ^ 2 := sum_nonneg fun n _ => by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h7

theorem integrable_rpow {p : ℝ} (hp : 0 < p) : Integrable (fun t => ‖g t‖ ^ p) circ :=
  Integrable.of_bound (hg.norm.pow_const p).aestronglyMeasurable (M ^ p)
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact hM t)

/-- The measure with density `|g|`. -/
theorem highPart_eq_withDensity (σ : ℝ) : ENNReal.ofReal (∫ t, ‖highPart σ g t‖ ∂circ) =
    (circ.withDensity fun t => ENNReal.ofReal ‖g t‖) {t | σ < ‖g t‖} := by
  have hs : MeasurableSet {t | σ < ‖g t‖} := measurableSet_lt measurable_const hg.norm
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    ofReal_integral_eq_lintegral_ofReal (integrable_highPart hg hM σ).norm
      (Filter.Eventually.of_forall fun t => norm_nonneg _)]
  refine lintegral_congr fun t => ?_
  by_cases h : σ < ‖g t‖
  · simp [highPart, h]
  · simp [highPart, h]

/-- Integration of the contribution of the large values. -/
theorem lintegral_high {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (p - 1) * ∫⁻ σ in Set.Ioi (0 : ℝ),
      (circ.withDensity fun t => ENNReal.ofReal ‖g t‖) {t | σ < ‖g t‖} * ENNReal.ofReal (σ ^ (p - 1 - 1)) =
      ENNReal.ofReal (∫ t, ‖g t‖ ^ p ∂circ) := by
  have hd : Measurable fun t => ENNReal.ofReal ‖g t‖ := hg.norm.ennreal_ofReal
  rw [← lintegral_rpow_eq_lintegral_meas_lt_mul _ (Filter.Eventually.of_forall fun t => norm_nonneg _)
      hg.norm.aemeasurable (by linarith : 0 < p - 1),
    lintegral_withDensity_eq_lintegral_mul _ hd (hg.norm.pow_const (p - 1)).ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal (integrable_rpow hg hM (by linarith))
      (Filter.Eventually.of_forall fun t => by positivity)]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1
  rcases eq_or_lt_of_le (norm_nonneg (g t)) with h | h
  · rw [← h, zero_mul, Real.zero_rpow (by linarith)]
  · rw [mul_comm, ← Real.rpow_add_one h.ne', sub_add_cancel]

/-- Integration of the contribution of the small values. -/
theorem lintegral_low {p : ℝ} (hp1 : 1 < p) (hp : p < 2) :
    ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ t, ‖lowPart σ g t‖ ^ 2 ∂circ) *
      ENNReal.ofReal (σ ^ (p - 3)) ≤ ENNReal.ofReal ((∫ t, ‖g t‖ ^ p ∂circ) / (2 - p)) := by
  let f : ℝ → ℝ → ENNReal := fun σ t => if ‖g t‖ ≤ σ then
    ENNReal.ofReal (‖g t‖ ^ 2) * ENNReal.ofReal (σ ^ (p - 3)) else 0
  have hf : Measurable (Function.uncurry f) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le (hg.norm.comp measurable_snd) measurable_fst
    · exact ((hg.norm.comp measurable_snd).pow_const 2).ennreal_ofReal.mul
        (measurable_fst.pow_const (p - 3)).ennreal_ofReal
  have h1 : ∀ σ : ℝ, ENNReal.ofReal (∫ t, ‖lowPart σ g t‖ ^ 2 ∂circ) * ENNReal.ofReal (σ ^ (p - 3)) =
      ∫⁻ t, f σ t ∂circ := by
    intro σ
    have h2 := (integrable_rpow (measurable_lowPart hg σ) (norm_lowPart_le hg hM σ) (p := 2) (by norm_num))
    simp only [Real.rpow_two] at h2
    rw [ofReal_integral_eq_lintegral_ofReal h2 (Filter.Eventually.of_forall fun t => by positivity),
      ← lintegral_mul_const _ ((measurable_lowPart hg σ).norm.pow_const 2).ennreal_ofReal]
    refine lintegral_congr fun t => ?_
    by_cases h : ‖g t‖ ≤ σ
    · simp [f, lowPart, h]
    · simp [f, lowPart, h]
  simp only [h1]
  rw [lintegral_lintegral_swap hf.aemeasurable, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal ((integrable_rpow hg hM (by linarith)).div_const _)
      (Filter.Eventually.of_forall fun t => div_nonneg (by positivity) (by linarith))]
  refine lintegral_mono fun t => ?_
  simp only
  rcases eq_or_lt_of_le (norm_nonneg (g t)) with h | h
  · have : ∀ σ, f σ t = 0 := fun σ => by
      simp only [f]
      rw [← h]
      simp
    simp [this]
  · have h3 : ∀ σ ∈ Set.Ioi (0 : ℝ), f σ t = (Set.Ici ‖g t‖).indicator
        (fun σ => ENNReal.ofReal (‖g t‖ ^ 2) * ENNReal.ofReal (σ ^ (p - 3))) σ := fun σ _ => by
      by_cases h4 : ‖g t‖ ≤ σ
      · simp [f, h4]
      · simp [f, h4]
    rw [setLIntegral_congr_fun measurableSet_Ioi h3]
    calc
      _ ≤ ∫⁻ σ, (Set.Ici ‖g t‖).indicator
          (fun σ => ENNReal.ofReal (‖g t‖ ^ 2) * ENNReal.ofReal (σ ^ (p - 3))) σ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (‖g t‖ ^ 2) * ∫⁻ σ in Set.Ioi ‖g t‖, ENNReal.ofReal (σ ^ (p - 3)) := by
          have hm : Measurable fun σ : ℝ => ENNReal.ofReal (σ ^ (p - 3)) :=
            (measurable_id.pow_const (p - 3)).ennreal_ofReal
          rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
            lintegral_const_mul _ hm]
      _ = ENNReal.ofReal (‖g t‖ ^ 2) * ENNReal.ofReal (‖g t‖ ^ (p - 2) / (2 - p)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) h)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun σ hσ =>
              Real.rpow_nonneg (h.trans hσ).le _)), integral_Ioi_rpow_of_lt (by linarith) h]
          congr 2
          have h5 : p - 3 + 1 = -(2 - p) := by ring
          have h6 : -(2 - p) = p - 2 := by ring
          rw [h5, neg_div_neg_eq, h6]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]
          congr 2
          rw [← Real.rpow_natCast, ← Real.rpow_add h]
          congr 1
          push_cast
          ring

/-- Marcinkiewicz interpolation with a free parameter `a`. -/
theorem interpolation_bound {p : ℝ} (hp1 : 1 < p) (a₁ b₁ : ℤ) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (∫ t, (‖specSum (Ico a₁ b₁) g t‖ / a) ^ p ∂circ) ≤
      ENNReal.ofReal (p * (128 / (a * (p - 1)) * ∫ t, ‖g t‖ ^ p ∂circ)) +
      ENNReal.ofReal (p * (4 / a ^ 2)) * ∫⁻ σ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (∑ n ∈ Ico a₁ b₁, ‖coef (lowPart σ g) n‖ ^ 2) * ENNReal.ofReal (σ ^ (p - 3)) := by
  set I := Ico a₁ b₁
  have hp0 : 0 < p := by linarith
  have hT : Continuous fun t => ‖specSum I g t‖ / a := by
    rw [specSum_eq_trigPoly]
    exact (continuous_trigPoly _ _).norm.div_const a
  set ν := circ.withDensity fun t => ENNReal.ofReal ‖g t‖ with hν
  have hTp : Continuous fun t => (‖specSum I g t‖ / a) ^ p := hT.rpow_const fun t => Or.inr hp0.le
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous hTp)
      (Filter.Eventually.of_forall fun t => by positivity),
    lintegral_rpow_eq_lintegral_meas_lt_mul _ (Filter.Eventually.of_forall fun t => by positivity)
      hT.measurable.aemeasurable hp0]
  have hmono : Measurable fun σ : ℝ => ν {t | σ < ‖g t‖} := by
    refine Antitone.measurable fun σ σ' h => measure_mono fun t (ht : σ' < ‖g t‖) => ?_
    exact lt_of_le_of_lt h ht
  have h1 : ∫⁻ σ in Set.Ioi (0 : ℝ), circ {t | σ < ‖specSum I g t‖ / a} * ENNReal.ofReal (σ ^ (p - 1)) ≤
      ∫⁻ σ in Set.Ioi (0 : ℝ), (ENNReal.ofReal (128 / a) *
        (ν {t | σ < ‖g t‖} * ENNReal.ofReal (σ ^ (p - 1 - 1))) + ENNReal.ofReal (4 / a ^ 2) *
        (ENNReal.ofReal (∑ n ∈ I, ‖coef (lowPart σ g) n‖ ^ 2) * ENNReal.ofReal (σ ^ (p - 3)))) := by
    refine setLIntegral_mono' measurableSet_Ioi fun σ hσ => ?_
    have hσ' : 0 < σ := hσ
    refine (mul_le_mul_left (distribution_le hg hM a₁ b₁ ha hσ') _).trans (le_of_eq ?_)
    rw [add_mul, ← highPart_eq_withDensity hg hM]
    have e8 : 0 ≤ ∫ t, ‖highPart σ g t‖ ∂circ := integral_nonneg fun t => norm_nonneg _
    have e9 : 0 ≤ ∑ n ∈ I, ‖coef (lowPart σ g) n‖ ^ 2 := sum_nonneg fun n _ => by positivity
    have e1 : σ ^ (p - 1) = σ ^ (p - 1 - 1) * σ := by
      rw [← Real.rpow_add_one hσ'.ne', sub_add_cancel]
    have e2 : σ ^ (p - 1) = σ ^ (p - 3) * σ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hσ']; congr 1; push_cast; ring
    congr 1
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), e1]
      congr 1
      field_simp
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), e2]
      congr 1
      change 4 / (a * σ) ^ 2 * (∑ n ∈ I, ‖coef (lowPart σ g) n‖ ^ 2) * (σ ^ (p - 3) * σ ^ 2) =
        4 / a ^ 2 * ((∑ n ∈ I, ‖coef (lowPart σ g) n‖ ^ 2) * σ ^ (p - 3))
      field_simp
  have h2 : ∫⁻ σ in Set.Ioi (0 : ℝ), ν {t | σ < ‖g t‖} * ENNReal.ofReal (σ ^ (p - 1 - 1)) =
      ENNReal.ofReal ((∫ t, ‖g t‖ ^ p ∂circ) / (p - 1)) := by
    have h3 := lintegral_high hg hM hp1
    have h4 : ENNReal.ofReal (p - 1) ≠ 0 := by simpa using hp1
    rw [ENNReal.ofReal_div_of_pos (by linarith), ← h3]
    rw [mul_comm, mul_div_assoc, ENNReal.div_self h4 (by simp), mul_one]
  have hm2 : Measurable fun σ : ℝ => ν {t | σ < ‖g t‖} * ENNReal.ofReal (σ ^ (p - 1 - 1)) :=
    hmono.mul (measurable_id.pow_const _).ennreal_ofReal
  rw [lintegral_add_left (hm2.const_mul _), lintegral_const_mul _ hm2, h2,
    lintegral_const_mul' _ _ (by simp)] at h1
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  have hN : 0 ≤ ∫ t, ‖g t‖ ^ p ∂circ := integral_nonneg fun t => by positivity
  have hp1' : 0 < p - 1 := by linarith
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul hp0.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

end truncation

/-! ### The endpoint estimate -/

theorem sum_lintegral_le {ι : Type*} (s : Finset ι) (μ : Measure ℝ) (f : ι → ℝ → ENNReal) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [sum_insert hi]
      exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

/-- The constant `p (128 / (p - 1) + 4)`. -/
noncomputable def interpConst (p : ℝ) : ℝ := p * (128 / (p - 1) + 4)

/-- **The endpoint estimate for bounded functions.** -/
theorem endpoint_bounded {p : ℝ} (hp1 : 1 < p) (hp : p < 2) {g : ℝ → ℂ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ t, ‖g t‖ ≤ M) {N : ℕ} (a b : Fin N → ℤ)
    (hdis : ∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) :
    ∑ i, (∫ t, ‖specSum (Ico (a i) (b i)) g t‖ ^ p ∂circ) ^ (1 / (p - 1)) ≤
      (3 - p) / (2 - p) * (interpConst p * ∫ t, ‖g t‖ ^ p ∂circ) ^ (1 / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hp2' : 0 < 2 - p := by linarith
  set A := ∫ t, ‖g t‖ ^ p ∂circ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun t => by positivity
  have hc : 0 < interpConst p := by unfold interpConst; positivity
  let x : Fin N → ℝ := fun i => ∫ t, ‖specSum (Ico (a i) (b i)) g t‖ ^ p ∂circ
  have hx0 : ∀ i, 0 ≤ x i := fun i => integral_nonneg fun t => by positivity
  let β : Fin N → ℝ → ℝ := fun i σ => ∑ n ∈ Ico (a i) (b i), ‖coef (lowPart σ g) n‖ ^ 2
  let B : Fin N → ENNReal := fun i =>
    ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (β i σ) * ENNReal.ofReal (σ ^ (p - 3))
  have hβ0 : ∀ i σ, 0 ≤ β i σ := fun i σ => sum_nonneg fun n _ => by positivity
  have hBsum : ∑ i, B i ≤ ENNReal.ofReal (A / (2 - p)) := by
    refine (sum_lintegral_le _ _ _).trans (le_trans ?_ (lintegral_low hg hM hp1 hp))
    refine lintegral_mono fun σ => ?_
    simp only
    rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hβ0 i σ]
    gcongr
    have h1 := bessel (measurable_lowPart hg σ) (norm_lowPart_le hg hM σ)
      (univ.biUnion fun i => Ico (a i) (b i))
    rwa [sum_biUnion fun i _ j _ hij => hdis i j hij] at h1
  have hBfin : ∀ i, B i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (by simp) ((single_le_sum (fun _ _ => zero_le) (mem_univ i)).trans hBsum)
  let β' : Fin N → ℝ := fun i => (B i).toReal
  have hb0 : ∀ i, 0 ≤ β' i := fun i => ENNReal.toReal_nonneg
  have hbsum : ∑ i, β' i ≤ A / (2 - p) := by
    have h1 := ENNReal.toReal_mono (by simp) hBsum
    rwa [ENNReal.toReal_sum fun i _ => hBfin i, ENNReal.toReal_ofReal (by positivity)] at h1
  -- the interpolation inequality in real form
  have hreal : ∀ i, ∀ s : ℝ, 0 < s →
      x i ≤ s ^ p * (p * (128 / (s * (p - 1)) * A) + p * (4 / s ^ 2) * β' i) := by
    intro i s hs
    have h1 := interpolation_bound hg hM hp1 (a i) (b i) hs
    have h2 : ∫ t, (‖specSum (Ico (a i) (b i)) g t‖ / s) ^ p ∂circ = x i / s ^ p := by
      simp only [Real.div_rpow (norm_nonneg _) hs.le]
      exact integral_div _ _
    have h3 : (∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (∑ n ∈ Ico (a i) (b i), ‖coef (lowPart σ g) n‖ ^ 2)
        * ENNReal.ofReal (σ ^ (p - 3))) = ENNReal.ofReal (β' i) := (ENNReal.ofReal_toReal (hBfin i)).symm
    rw [h2, h3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (hb0 i)), ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (by positivity) (mul_nonneg (by positivity) (hb0 i))), div_le_iff₀ (by positivity)] at h1
    linarith
  rcases eq_or_lt_of_le hA0 with hA1 | hA1
  · -- the trivial case
    have hz : ∀ i, x i = 0 := fun i => by
      have h1 : β' i ≤ 0 := by
        refine (single_le_sum (fun j _ => hb0 j) (mem_univ i)).trans (hbsum.trans ?_)
        rw [← hA1, zero_div]
      have h2 := hreal i 1 one_pos
      rw [← hA1] at h2
      have h3 := hx0 i
      simp only [Real.one_rpow, mul_zero, zero_add, one_mul] at h2
      nlinarith
    have h1 : ∑ i, x i ^ (1 / (p - 1)) = 0 := sum_eq_zero fun i _ => by
      rw [hz i, Real.zero_rpow (by positivity)]
    change ∑ i, x i ^ (1 / (p - 1)) ≤ _
    rw [h1]
    exact mul_nonneg (div_nonneg (by linarith) hp2'.le) (by positivity)
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp only [univ_eq_empty, sum_empty]
      exact mul_nonneg (div_nonneg (by linarith) hp2'.le) (by positivity)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    -- the choice of the levels
    let s : Fin N → ℝ := fun i => (β' i + A / N) / A
    have hs0 : ∀ i, 0 < s i := fun i => div_pos (add_pos_of_nonneg_of_pos (hb0 i) (by positivity)) hA1
    have hssum : ∑ i, s i ≤ (3 - p) / (2 - p) := by
      simp only [s]
      rw [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_le_iff₀ hA1]
      have h1 : (N : ℝ) * (A / N) = A := by field_simp
      have h2 : (3 - p) / (2 - p) * A = A / (2 - p) + A := by field_simp; ring
      linarith
    have hxi : ∀ i, x i ≤ s i ^ (p - 1) * (interpConst p * A) := fun i => by
      have h1 := hreal i (s i) (hs0 i)
      have h2 : β' i ≤ s i * A := by
        simp only [s]
        rw [div_mul_cancel₀ _ hA1.ne']
        have : 0 < A / N := by positivity
        linarith
      have h3 : s i ^ p = s i ^ (p - 1) * s i := by
        rw [← Real.rpow_add_one (hs0 i).ne', sub_add_cancel]
      have hsi := hs0 i
      calc x i ≤ s i ^ p * (p * (128 / (s i * (p - 1)) * A) + p * (4 / s i ^ 2) * β' i) := h1
        _ ≤ s i ^ p * (p * (128 / (s i * (p - 1)) * A) + p * (4 / s i ^ 2) * (s i * A)) := by gcongr
        _ = _ := by
            rw [h3, interpConst]
            field_simp
    change ∑ i, x i ^ (1 / (p - 1)) ≤ _
    calc ∑ i, x i ^ (1 / (p - 1)) ≤ ∑ i, s i * (interpConst p * A) ^ (1 / (p - 1)) := by
          refine sum_le_sum fun i _ => ?_
          have hsi := hs0 i
          calc x i ^ (1 / (p - 1)) ≤ (s i ^ (p - 1) * (interpConst p * A)) ^ (1 / (p - 1)) :=
                Real.rpow_le_rpow (hx0 i) (hxi i) (by positivity)
            _ = _ := by
                rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hsi.le,
                  mul_one_div_cancel hp1'.ne', Real.rpow_one]
      _ = (∑ i, s i) * (interpConst p * A) ^ (1 / (p - 1)) := (sum_mul _ _ _).symm
      _ ≤ _ := by gcongr

/-- The constant of the endpoint decompositions. -/
noncomputable def endpointConst (p : ℝ) : ℝ :=
  interpConst p ^ (1 / p) * ((3 - p) / (2 - p)) ^ ((p - 1) / p)

theorem endpointConst_nonneg {p : ℝ} (hp1 : 1 < p) (hp : p < 2) : 0 ≤ endpointConst p := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 ≤ (3 - p) / (2 - p) := div_nonneg (by linarith) (by linarith)
  unfold endpointConst interpConst
  positivity

theorem coef_trigPoly (S : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    coef (trigPoly S c) n = if n ∈ S then c n else 0 := by
  have hi : ∀ (z : ℂ) (k : ℤ), Integrable (fun t : ℝ => z * expi (k * t)) circ := fun z k =>
    integrable_of_continuous (continuous_const.mul
      (continuous_expi.comp (continuous_const.mul continuous_id)))
  have h1 : ∀ s, trigPoly S c s * expi (-(n * s)) = ∑ m ∈ S, c m * expi ((m - n : ℤ) * s) := by
    intro s
    simp only [trigPoly, sum_mul, smul_eq_mul]
    refine sum_congr rfl fun m _ => ?_
    have : expi ((m - n : ℤ) * s) = expi (m * s) * expi (-(n * s)) := by
      rw [← expi_add]; congr 1; push_cast; ring
    rw [this]
    ring
  simp only [coef, h1]
  rw [integral_finsetSum _ fun m _ => hi _ _]
  simp only [integral_const_mul, integral_expi_int, sub_eq_zero, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' S n c]

theorem specSum_trigPoly (I S : Finset ℤ) (c : ℤ → ℂ) :
    specSum I (trigPoly S c) = trigPoly (S ∩ I) c := by
  funext t
  simp only [specSum, trigPoly, coef_trigPoly, smul_eq_mul, ite_mul, zero_mul]
  rw [← sum_filter, inter_comm, filter_mem_eq_inter]
  exact sum_congr rfl fun n _ => mul_comm _ _

/-- **The lower endpoint decomposition.** For `1 < p < 2` scalar functions on the circle satisfy the
lower `ℓ^{p'} (L^p)` decomposition, `p' = p / (p - 1)`. -/
theorem lowerCircle_endpoint {p : ℝ} (hp1 : 1 < p) (hp : p < 2) :
    LowerCircle (p / (p - 1)) p ℂ (endpointConst p) := by
  intro N a b hdis S c
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have h1 := endpoint_bounded hp1 hp (continuous_trigPoly S c).measurable (norm_trigPoly_le S c) a b hdis
  simp only [specSum_trigPoly] at h1
  have e1 : p / (p - 1) / p = 1 / (p - 1) := by field_simp
  have hA0 : 0 ≤ circlePow p (trigPoly S c) := integral_nonneg fun t => by positivity
  have hk : 0 ≤ (3 - p) / (2 - p) := div_nonneg (by linarith) (by linarith)
  have hc : 0 ≤ interpConst p := by unfold interpConst; positivity
  have e2 : endpointConst p ^ (p / (p - 1)) = interpConst p ^ (1 / (p - 1)) * ((3 - p) / (2 - p)) := by
    rw [endpointConst, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc,
      ← Real.rpow_mul hk]
    have a1 : 1 / p * (p / (p - 1)) = 1 / (p - 1) := by field_simp
    have a2 : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp
    rw [a1, a2, Real.rpow_one]
  rw [e1, e2]
  refine h1.trans (le_of_eq ?_)
  change _ * (interpConst p * circlePow p (trigPoly S c)) ^ (1 / (p - 1)) = _
  rw [Real.mul_rpow hc hA0]
  ring

/-- **The upper endpoint decomposition.** For `1 < p < 2` with conjugate exponent `r = p / (p - 1)` scalar
functions on the circle satisfy the upper `ℓ^p (L^r)` decomposition. -/
theorem upperCircle_endpoint {p : ℝ} (hp1 : 1 < p) (hp : p < 2) :
    UpperCircle p (p / (p - 1)) ℂ (endpointConst p) := by
  intro N a b hdis S c hS
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  set r := p / (p - 1) with hr
  have hr0 : 0 < r := by positivity
  have hr2 : 2 < r := by rw [hr, lt_div_iff₀ hp1']; linarith
  have hpr : p.HolderConjugate r := (Real.holderConjugate_iff).mpr ⟨hp1, by rw [hr]; field_simp; ring⟩
  have e1 : p / r = p - 1 := by rw [hr]; field_simp
  set f := trigPoly S c with hf
  have hfc : Continuous f := continuous_trigPoly S c
  let I : Fin N → Finset ℤ := fun i => Ico (a i) (b i)
  let fi : Fin N → ℝ → ℂ := fun i => trigPoly (S ∩ I i) c
  have hfic : ∀ i, Continuous (fi i) := fun i => continuous_trigPoly _ _
  set A := ∫ t, ‖f t‖ ^ r ∂circ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun t => by positivity
  -- the dual function
  let h : ℝ → ℂ := fun t => ((‖f t‖ ^ (r - 2) : ℝ) : ℂ) * f t
  have hhc : Continuous h := (Complex.continuous_ofReal.comp
    (hfc.norm.rpow_const fun t => Or.inr (by linarith))).mul hfc
  have hhn : ∀ t, ‖h t‖ = ‖f t‖ ^ (r - 1) := fun t => by
    simp only [h]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_lt_of_le (norm_nonneg (f t)) with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  have hhM : ∀ t, ‖h t‖ ≤ (∑ n ∈ S, ‖c n‖) ^ (r - 1) := fun t => by
    rw [hhn]
    gcongr
    · linarith
    · exact norm_trigPoly_le S c t
  have hhp : ∫ t, ‖h t‖ ^ p ∂circ = A := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hhn]
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    rw [hr]; field_simp; ring
  have hlow := endpoint_bounded hp1 hp hhc.measurable hhM a b hdis
  rw [hhp] at hlow
  -- the decomposition of `f`
  have hsum : ∀ t, f t = ∑ i, fi i t := fun t => by
    have h1 : S = univ.biUnion fun i => S ∩ I i := by
      ext n
      simp only [mem_biUnion, mem_univ, true_and, mem_inter]
      exact ⟨fun hn => (hS n hn).imp fun i hi => ⟨hn, hi⟩, fun ⟨i, hi, _⟩ => hi⟩
    simp only [hf, fi, trigPoly]
    conv_lhs => rw [h1]
    rw [sum_biUnion]
    intro i _ j _ hij
    exact (hdis i j hij).mono inter_subset_right inter_subset_right
  let Ti : Fin N → ℝ → ℂ := fun i => specSum (I i) h
  have hTic : ∀ i, Continuous (Ti i) := fun i => by
    simp only [Ti, specSum_eq_trigPoly]; exact continuous_trigPoly _ _
  have hmem : ∀ (F : ℝ → ℂ) (q : ENNReal), Continuous F → MemLp F q circ := fun F q hF => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hF.continuousOn
    refine MemLp.of_bound hF.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht => hC t (Set.Ioc_subset_Icc_self ht))
  have hpair : ∀ i, ∫ t, fi i t * (starRingEnd ℂ) (h t) ∂circ =
      ∫ t, fi i t * (starRingEnd ℂ) (Ti i t) ∂circ := by
    intro i
    have hci : ∀ F : ℝ → ℂ, Continuous F → Integrable F circ := fun F hF => integrable_of_continuous hF
    have h1 : ∫ t, fi i t * (starRingEnd ℂ) (h t) ∂circ =
        (starRingEnd ℂ) (∫ t, h t * (starRingEnd ℂ) (fi i t) ∂circ) := by
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [map_mul, Complex.conj_conj]
      ring
    have h2 : ∫ t, fi i t * (starRingEnd ℂ) (Ti i t) ∂circ =
        ∑ n ∈ I i, (if n ∈ S ∩ I i then c n else 0) * (starRingEnd ℂ) (coef h n) := by
      simp only [Ti, specSum_eq_trigPoly]
      rw [integral_mul_conj_trigPoly (hci _ (hfic i))]
      simp only [fi, coef_trigPoly]
    rw [h1, h2, integral_mul_conj_trigPoly (hci _ hhc), map_sum]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr inter_subset_right]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  let y : Fin N → ℝ := fun i => (∫ t, ‖fi i t‖ ^ r ∂circ) ^ (1 / r)
  let z : Fin N → ℝ := fun i => (∫ t, ‖Ti i t‖ ^ p ∂circ) ^ (1 / p)
  have hx0 : ∀ i, 0 ≤ ∫ t, ‖fi i t‖ ^ r ∂circ := fun i => integral_nonneg fun t => by positivity
  have hz0' : ∀ i, 0 ≤ ∫ t, ‖Ti i t‖ ^ p ∂circ := fun i => integral_nonneg fun t => by positivity
  have hy0 : ∀ i, 0 ≤ y i := fun i => Real.rpow_nonneg (hx0 i) _
  have hz0 : ∀ i, 0 ≤ z i := fun i => Real.rpow_nonneg (hz0' i) _
  have hA1 : A ≤ ∑ i, y i * z i := by
    have h1 : (A : ℂ) = ∑ i, ∫ t, fi i t * (starRingEnd ℂ) (Ti i t) ∂circ := by
      have i1 : ∀ i ∈ (univ : Finset (Fin N)), Integrable (fun t => fi i t * (starRingEnd ℂ) (h t)) circ :=
        fun i _ => integrable_of_continuous ((hfic i).mul (Complex.continuous_conj.comp hhc))
      rw [← sum_congr rfl fun i _ => hpair i, ← integral_finsetSum _ i1, hA, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
      rw [← sum_mul, ← hsum t]
      simp only [h, map_mul, Complex.conj_ofReal]
      rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
      congr 1
      rcases eq_or_lt_of_le (norm_nonneg (f t)) with h0 | h0
      · rw [← h0]; simp [Real.zero_rpow hr0.ne']
      · rw [← Real.rpow_natCast, ← Real.rpow_add h0]; congr 1; push_cast; ring
    have h2 : A = ‖(A : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hA0]
    rw [h2, h1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, RCLike.norm_conj]
    exact integral_mul_norm_le_Lp_mul_Lq hpr.symm (hmem _ _ (hfic i)) (hmem _ _ (hTic i))
  have hA2 := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpr (fun i _ => hy0 i) (fun i _ => hz0 i)
  have hzr : ∑ i, z i ^ r = ∑ i, (∫ t, ‖Ti i t‖ ^ p ∂circ) ^ (1 / (p - 1)) :=
    sum_congr rfl fun i _ => by
      simp only [z]
      rw [← Real.rpow_mul (hz0' i)]
      congr 1
      rw [hr]; field_simp
  have hyr : ∑ i, y i ^ p = ∑ i, circlePow r (trigPoly (S ∩ Ico (a i) (b i)) c) ^ (p / r) :=
    sum_congr rfl fun i _ => by
      simp only [y]
      rw [← Real.rpow_mul (hx0 i), one_div_mul_eq_div]
      rfl
  have hc : 0 < interpConst p := by unfold interpConst; positivity
  have hk : 0 < (3 - p) / (2 - p) := div_pos (by linarith) (by linarith)
  set Y := ∑ i, y i ^ p with hY
  have hY0 : 0 ≤ Y := sum_nonneg fun i _ => Real.rpow_nonneg (hy0 i) _
  have hA3 : A ≤ Y ^ (1 / p) * (endpointConst p * A ^ (1 / p)) := by
    refine hA1.trans (hA2.trans ?_)
    rw [hzr]
    have h1 : (∑ i, (∫ t, ‖Ti i t‖ ^ p ∂circ) ^ (1 / (p - 1))) ^ (1 / r) ≤
        ((3 - p) / (2 - p) * (interpConst p * A) ^ (1 / (p - 1))) ^ (1 / r) :=
      Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hz0' i) _) hlow (by positivity)
    have h2 : ((3 - p) / (2 - p) * (interpConst p * A) ^ (1 / (p - 1))) ^ (1 / r) =
        endpointConst p * A ^ (1 / p) := by
      rw [Real.mul_rpow hk.le (by positivity), ← Real.rpow_mul (by positivity),
        show 1 / (p - 1) * (1 / r) = 1 / p by rw [hr]; field_simp, Real.mul_rpow hc.le hA0,
        endpointConst, show 1 / r = (p - 1) / p by rw [hr]; field_simp]
      ring
    rw [h2] at h1
    gcongr
  rw [← hyr, e1]
  change A ^ (p - 1) ≤ _
  rcases eq_or_lt_of_le hA0 with h0 | h0
  · rw [← h0, Real.zero_rpow hp1'.ne']
    exact mul_nonneg (Real.rpow_nonneg (endpointConst_nonneg hp1 hp) _) hY0
  · have hA4 : A ^ ((p - 1) / p) ≤ endpointConst p * Y ^ (1 / p) := by
      have h1 : A = A ^ ((p - 1) / p) * A ^ (1 / p) := by
        rw [← Real.rpow_add h0]
        have : (p - 1) / p + 1 / p = 1 := by field_simp; ring
        rw [this, Real.rpow_one]
      have h2 : 0 < A ^ (1 / p) := by positivity
      refine le_of_mul_le_mul_right ?_ h2
      rw [← h1]
      linarith
    calc A ^ (p - 1) = (A ^ ((p - 1) / p)) ^ p := by
          rw [← Real.rpow_mul hA0]; congr 1; field_simp
      _ ≤ (endpointConst p * Y ^ (1 / p)) ^ p := by gcongr
      _ = _ := by
          rw [Real.mul_rpow (endpointConst_nonneg hp1 hp) (by positivity), ← Real.rpow_mul hY0,
            one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]

end SteinAndFourier
