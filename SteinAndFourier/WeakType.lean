import Mathlib

/-!
# A uniform weak type estimate for partial Fourier sums over intervals

For an integrable function `g` on the circle, modelled by the interval `(0, 1]`, and for all integers `a`
and `N` the partial sum `∑ a ≤ n < a + N` of the Fourier series satisfies a weak type `(1, 1)` estimate
with the constant `64`, independent of `a` and `N`. The proof uses the harmonic measure argument: for a
nonnegative function the Cauchy integral `Q` has a nonnegative real part, and `Q / (Q + l)` has the mean
value property.
-/

open Finset MeasureTheory
open scoped Real

namespace SteinAndFourier

/-- The normalised measure of the circle, carried by the interval `(0, 1]`. -/
noncomputable def circ : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure circ := by
  constructor
  simp [circ]

/-- The character `x ↦ exp (2 π i x)`. -/
noncomputable def expi (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

theorem norm_expi (x : ℝ) : ‖expi x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem expi_ne_zero (x : ℝ) : expi x ≠ 0 := Complex.exp_ne_zero _

theorem expi_add (x y : ℝ) : expi (x + y) = expi x * expi y := by
  rw [expi, expi, expi, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expi_zero : expi 0 = 1 := by simp [expi]

theorem expi_neg_mul (x : ℝ) : expi (-x) * expi x = 1 := by
  rw [← expi_add, neg_add_cancel, expi_zero]

theorem expi_natCast_mul (k : ℕ) (x : ℝ) : expi (k * x) = expi x ^ k := by
  rw [expi, expi, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem expi_intCast (n : ℤ) : expi n = 1 := by
  rw [expi, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

theorem conj_expi (x : ℝ) : (starRingEnd ℂ) (expi x) = expi (-x) := by
  rw [expi, expi, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem continuous_expi : Continuous expi := by
  unfold expi
  fun_prop

/-! ### Cauchy integrals -/

theorem one_sub_norm_le {z w : ℂ} (hw : ‖w‖ = 1) : 1 - ‖z‖ ≤ ‖1 - z * w‖ := by
  have := norm_sub_norm_le (1 : ℂ) (z * w)
  rwa [norm_mul, hw, mul_one, norm_one] at this

theorem one_sub_ne_zero {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ = 1) : 1 - z * w ≠ 0 := by
  have := one_sub_norm_le (z := z) hw
  rw [← norm_pos_iff]
  linarith

/-- The Cauchy integral of a function on the circle. -/
noncomputable def cauchyInt (h : ℝ → ℂ) (z : ℂ) : ℂ := ∫ s, h s * (1 - z * expi (-s))⁻¹ ∂circ

theorem continuous_kernel {z : ℂ} (hz : ‖z‖ < 1) : Continuous fun s : ℝ => (1 - z * expi (-s))⁻¹ := by
  have h1 : Continuous fun s : ℝ => 1 - z * expi (-s) := by
    have := continuous_expi
    fun_prop
  exact h1.inv₀ fun s => one_sub_ne_zero hz (norm_expi _)

theorem norm_kernel_le {z : ℂ} (hz : ‖z‖ < 1) (s : ℝ) : ‖(1 - z * expi (-s))⁻¹‖ ≤ (1 - ‖z‖)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (by linarith) (one_sub_norm_le (norm_expi _))

theorem integrable_kernel {h : ℝ → ℂ} (hh : Integrable h circ) {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable (fun s => h s * (1 - z * expi (-s))⁻¹) circ :=
  hh.mul_bdd (continuous_kernel hz).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => norm_kernel_le hz s)

theorem differentiableAt_cauchyInt {h : ℝ → ℂ} (hh : Integrable h circ) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (cauchyInt h) z := by
  set ρ : ℝ := (1 + ‖z‖) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρ2 : ‖z‖ < ρ := by rw [hρ]; linarith
  have hs : Metric.ball (0 : ℂ) ρ ∈ nhds z :=
    Metric.isOpen_ball.mem_nhds (by simpa using hρ2)
  have hball : ∀ x ∈ Metric.ball (0 : ℂ) ρ, ‖x‖ < ρ := fun x hx => by simpa using hx
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := circ) (x₀ := z) (𝕜 := ℂ)
    (F := fun z s => h s * (1 - z * expi (-s))⁻¹)
    (F' := fun z s => h s * (expi (-s) * ((1 - z * expi (-s))⁻¹) ^ 2))
    (bound := fun s => ‖h s‖ * ((1 - ρ)⁻¹) ^ 2) hs
    (Filter.eventually_of_mem hs fun x hx =>
      (integrable_kernel hh ((hball x hx).trans hρ1)).aestronglyMeasurable)
    (integrable_kernel hh hz)
    (hh.aestronglyMeasurable.mul ((continuous_expi.comp continuous_neg).mul
      ((continuous_kernel hz).pow 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s x hx => by
      have hx1 := hball x hx
      rw [norm_mul, norm_mul, norm_expi, one_mul, norm_pow]
      gcongr
      refine (norm_kernel_le (hx1.trans hρ1) s).trans ?_
      exact inv_anti₀ (by linarith) (by linarith))
    (hh.norm.mul_const _)
    (Filter.Eventually.of_forall fun s x hx => by
      have hx1 := one_sub_ne_zero ((hball x hx).trans hρ1) (norm_expi (-s))
      have h1 : HasDerivAt (fun x : ℂ => 1 - x * expi (-s)) (-expi (-s)) x := by
        simpa using ((hasDerivAt_id x).mul_const (expi (-s))).const_sub 1
      refine ((h1.inv hx1).const_mul (h s)).congr_deriv ?_
      field_simp)
  exact key.2.differentiableAt

theorem re_kernel_nonneg {z : ℂ} (hz : ‖z‖ < 1) (s : ℝ) : 0 ≤ ((1 - z * expi (-s))⁻¹).re := by
  rw [Complex.inv_re]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  have h1 := Complex.re_le_norm (z * expi (-s))
  rw [norm_mul, norm_expi, mul_one] at h1
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- Real integrable functions are integrable as complex functions. -/
theorem integrable_coe {u : ℝ → ℝ} (hu : Integrable u circ) : Integrable (fun s => (u s : ℂ)) circ :=
  Complex.ofRealCLM.integrable_comp hu

theorem integral_re_comm {f : ℝ → ℂ} (hf : Integrable f circ) :
    ∫ s, (f s).re ∂circ = (∫ s, f s ∂circ).re :=
  Complex.reCLM.integral_comp_comm hf

theorem re_cauchyInt_nonneg {u : ℝ → ℝ} (hu : Integrable u circ) (h0 : ∀ s, 0 ≤ u s) {z : ℂ}
    (hz : ‖z‖ < 1) : 0 ≤ (cauchyInt (fun s => (u s : ℂ)) z).re := by
  rw [cauchyInt, ← integral_re_comm (integrable_kernel (integrable_coe hu) hz)]
  refine integral_nonneg fun s => ?_
  simp only [Complex.re_ofReal_mul]
  exact mul_nonneg (h0 s) (re_kernel_nonneg hz s)

/-- Mean values over circles in terms of the parameter in `(0, 1]`. -/
theorem circleAverage_eq (G : ℂ → ℂ) (r : ℝ) : Real.circleAverage G 0 r = ∫ t, G (r * expi t) ∂circ := by
  have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun θ => G (circleMap 0 r θ)) (c := 2 * π) (by positivity)
  rw [mul_zero, mul_one] at h1
  rw [Real.circleAverage, ← h1, intervalIntegral.integral_of_le zero_le_one, circ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [circleMap, expi]

/-- Weak type estimate for the Cauchy integral of a nonnegative function. -/
theorem weak_cauchyInt_nonneg {u : ℝ → ℝ} (hu : Integrable u circ) (h0 : ∀ s, 0 ≤ u s) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) {l : ℝ} (hl : 0 < l) :
    l * circ.real {t | l ≤ ‖cauchyInt (fun s => (u s : ℂ)) (r * expi t)‖} ≤ 2 * ∫ s, u s ∂circ := by
  set Q := cauchyInt fun s => (u s : ℂ) with hQ
  set M := ∫ s, u s ∂circ with hM
  have hM0 : 0 ≤ M := integral_nonneg h0
  let G : ℂ → ℂ := fun z => Q z / (Q z + l)
  have hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (Q z).re := fun z hz => re_cauchyInt_nonneg hu h0 hz
  have hne : ∀ z : ℂ, ‖z‖ < 1 → Q z + l ≠ 0 := fun z hz h => by
    have h1 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h1
    linarith [hre z hz]
  have hd : DifferentiableOn ℂ G (Metric.ball 0 1) := fun z hz => by
    have hz' : ‖z‖ < 1 := by simpa using hz
    have h1 := differentiableAt_cauchyInt (integrable_coe hu) hz'
    exact (h1.div (h1.add_const _) (hne z hz')).differentiableWithinAt
  have hmean : ∫ t, G (r * expi t) ∂circ = G 0 := by
    rw [← circleAverage_eq]
    refine (hd.diffContOnCl_ball ?_).circleAverage
    rw [abs_of_nonneg hr0]
    exact Metric.closedBall_subset_ball hr
  have hQ0 : Q 0 = M := by
    simp only [hQ, cauchyInt, zero_mul, sub_zero, inv_one, mul_one, hM]
    exact integral_ofReal
  have hnorm : ∀ t, ‖(r * expi t : ℂ)‖ < 1 := fun t => by
    rw [norm_mul, norm_expi, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr
  have hcont : Continuous fun t : ℝ => G (r * expi t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h0 : (r * expi t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact hnorm t
    have h1 : ContinuousAt G (r * expi t) :=
      (hd.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => (r * expi t : ℂ)) t :=
      (continuous_const.mul continuous_expi).continuousAt
    exact ContinuousAt.comp (g := G) (f := fun t : ℝ => (r * expi t : ℂ)) (x := t) h1 h2
  have hint : Integrable (fun t : ℝ => G (r * expi t)) circ := hcont.integrableOn_Ioc
  have hreG : ∀ z : ℂ, ‖z‖ < 1 → (G z).re = (Complex.normSq (Q z) + l * (Q z).re) /
      Complex.normSq (Q z + l) := fun z hz => by
    have h1 : Complex.normSq (Q z + l) ≠ 0 := by simpa using hne z hz
    simp only [G, Complex.div_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      add_zero]
    rw [← add_div, Complex.normSq_apply (Q z)]
    congr 1
    ring
  have hG0 : ∀ t, 0 ≤ (G (r * expi t)).re := fun t => by
    rw [hreG _ (hnorm t)]
    have := hre _ (hnorm t)
    have := Complex.normSq_nonneg (Q (r * expi t))
    exact div_nonneg (by positivity) (Complex.normSq_nonneg _)
  have hG1 : ∀ t, l ≤ ‖Q (r * expi t)‖ → 1 / 2 ≤ (G (r * expi t)).re := fun t ht => by
    have h1 := hne _ (hnorm t)
    have h2 := hre _ (hnorm t)
    rw [hreG _ (hnorm t), div_le_div_iff₀ (by norm_num) (Complex.normSq_pos.mpr h1)]
    have h3 : l ^ 2 ≤ Complex.normSq (Q (r * expi t)) := by
      rw [Complex.normSq_eq_norm_sq]; gcongr
    have h4 : Complex.normSq (Q (r * expi t) + l) =
        Complex.normSq (Q (r * expi t)) + 2 * l * (Q (r * expi t)).re + l ^ 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, add_zero]
      ring
    rw [h4]
    linarith
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := circ)
    (Filter.Eventually.of_forall hG0) (Complex.reCLM.integrable_comp hint) (1 / 2)
  have hreint : ∫ t, (G (r * expi t)).re ∂circ = M / (M + l) := by
    rw [integral_re_comm hint, hmean]
    simp only [G, hQ0]
    rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
  have hsub : circ.real {t | l ≤ ‖Q (r * expi t)‖} ≤ circ.real {t | 1 / 2 ≤ (G (r * expi t)).re} :=
    measureReal_mono fun t ht => hG1 t ht
  have h5 : 1 / 2 * circ.real {t | 1 / 2 ≤ (G (r * expi t)).re} ≤ M / (M + l) := by
    rw [← hreint]; exact hmark
  have h6 : l * (M / (M + l)) ≤ M := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

/-- Weak type estimate for the Cauchy integral of an integrable function. -/
theorem weak_cauchyInt {h : ℝ → ℂ} (hh : Integrable h circ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) {l : ℝ} (hl : 0 < l) :
    l * circ.real {t | l ≤ ‖cauchyInt h (r * expi t)‖} ≤ 16 * ∫ s, ‖h s‖ ∂circ := by
  let u₁ : ℝ → ℝ := fun s => max (h s).re 0
  let u₂ : ℝ → ℝ := fun s => max (-(h s).re) 0
  let u₃ : ℝ → ℝ := fun s => max (h s).im 0
  let u₄ : ℝ → ℝ := fun s => max (-(h s).im) 0
  have i₁ : Integrable u₁ circ := hh.re.pos_part
  have i₂ : Integrable u₂ circ := hh.re.neg.pos_part
  have i₃ : Integrable u₃ circ := hh.im.pos_part
  have i₄ : Integrable u₄ circ := hh.im.neg.pos_part
  have hdec : ∀ s, h s = (u₁ s : ℂ) - u₂ s + Complex.I * u₃ s - Complex.I * u₄ s := fun s => by
    have a1 : max (h s).re 0 - max (-(h s).re) 0 = (h s).re := max_zero_sub_eq_self _
    have a2 : max (h s).im 0 - max (-(h s).im) 0 = (h s).im := max_zero_sub_eq_self _
    apply Complex.ext
    · simp only [u₁, u₂, u₃, u₄, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]
      linarith
    · simp only [u₁, u₂, u₃, u₄, Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]
      linarith
  have hsum : ∫ s, u₁ s ∂circ + ∫ s, u₂ s ∂circ + ∫ s, u₃ s ∂circ + ∫ s, u₄ s ∂circ ≤
      2 * ∫ s, ‖h s‖ ∂circ := by
    have k₁ : Integrable (fun s => u₁ s + u₂ s) circ := i₁.add i₂
    have k₂ : Integrable (fun s => u₁ s + u₂ s + u₃ s) circ := k₁.add i₃
    rw [← integral_add i₁ i₂, ← integral_add k₁ i₃, ← integral_add k₂ i₄, ← integral_const_mul]
    refine integral_mono (k₂.add i₄) (hh.norm.const_mul 2) fun s => ?_
    have a1 : max (h s).re 0 + max (-(h s).re) 0 = |(h s).re| := max_zero_add_max_neg_zero_eq_abs_self _
    have a2 : max (h s).im 0 + max (-(h s).im) 0 = |(h s).im| := max_zero_add_max_neg_zero_eq_abs_self _
    have a3 := Complex.abs_re_le_norm (h s)
    have a4 := Complex.abs_im_le_norm (h s)
    simp only [u₁, u₂, u₃, u₄, Pi.add_apply]
    linarith
  have hQ : ∀ z : ℂ, ‖z‖ < 1 → cauchyInt h z = cauchyInt (fun s => (u₁ s : ℂ)) z -
      cauchyInt (fun s => (u₂ s : ℂ)) z + Complex.I * cauchyInt (fun s => (u₃ s : ℂ)) z -
      Complex.I * cauchyInt (fun s => (u₄ s : ℂ)) z := fun z hz => by
    have j₁ := integrable_kernel (integrable_coe i₁) hz
    have j₂ := integrable_kernel (integrable_coe i₂) hz
    have j₃ := (integrable_kernel (integrable_coe i₃) hz).const_mul Complex.I
    have j₄ := (integrable_kernel (integrable_coe i₄) hz).const_mul Complex.I
    have k₁ : Integrable (fun s => (u₁ s : ℂ) * (1 - z * expi (-s))⁻¹ -
      (u₂ s : ℂ) * (1 - z * expi (-s))⁻¹) circ := j₁.sub j₂
    have k₂ : Integrable (fun s => (u₁ s : ℂ) * (1 - z * expi (-s))⁻¹ -
      (u₂ s : ℂ) * (1 - z * expi (-s))⁻¹ + Complex.I * ((u₃ s : ℂ) * (1 - z * expi (-s))⁻¹)) circ :=
      k₁.add j₃
    simp only [cauchyInt]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub j₁ j₂, ← integral_add k₁ j₃,
      ← integral_sub k₂ j₄]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hdec s]
    ring
  have hnorm : ∀ t, ‖(r * expi t : ℂ)‖ < 1 := fun t => by
    rw [norm_mul, norm_expi, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr
  let E : (ℝ → ℝ) → Set ℝ := fun u => {t | l / 4 ≤ ‖cauchyInt (fun s => (u s : ℂ)) (r * expi t)‖}
  have hsub : {t | l ≤ ‖cauchyInt h (r * expi t)‖} ⊆ ((E u₁ ∪ E u₂) ∪ E u₃) ∪ E u₄ := by
    intro t ht
    by_contra hc
    simp only [E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have h1 : l ≤ ‖cauchyInt h (r * expi t)‖ := ht
    rw [hQ _ (hnorm t)] at h1
    have h2 := (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_sub_le _ _) _)) _) |>.trans' h1
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul] at h2
    linarith
  have w := fun (u : ℝ → ℝ) (hu : Integrable u circ) (h0 : ∀ s, 0 ≤ u s) =>
    weak_cauchyInt_nonneg hu h0 hr0 hr (l := l / 4) (by positivity)
  have w₁ := w u₁ i₁ fun s => le_max_right _ _
  have w₂ := w u₂ i₂ fun s => le_max_right _ _
  have w₃ := w u₃ i₃ fun s => le_max_right _ _
  have w₄ := w u₄ i₄ fun s => le_max_right _ _
  have hm : circ.real {t | l ≤ ‖cauchyInt h (r * expi t)‖} ≤
      circ.real (E u₁) + circ.real (E u₂) + circ.real (E u₃) + circ.real (E u₄) := by
    refine (measureReal_mono hsub).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    gcongr
    refine (measureReal_union_le _ _).trans ?_
    gcongr
    exact measureReal_union_le _ _
  have hm' := mul_le_mul_of_nonneg_left hm hl.le
  simp only [E] at hm'
  linarith

/-! ### Partial sums -/

/-- The Fourier coefficients of a function on the circle. -/
noncomputable def coef (g : ℝ → ℂ) (n : ℤ) : ℂ := ∫ s, g s * expi (-(n * s)) ∂circ

/-- The part of the Fourier series of `g` with frequencies in a finite set. -/
noncomputable def specSum (S : Finset ℤ) (g : ℝ → ℂ) (t : ℝ) : ℂ := ∑ n ∈ S, coef g n * expi (n * t)

theorem integrable_mul_expi {g : ℝ → ℂ} (hg : Integrable g circ) (a : ℝ) :
    Integrable (fun s => g s * expi (a * s)) circ :=
  hg.mul_bdd (c := 1) (continuous_expi.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (norm_expi _).le)

theorem abel_sum {g : ℝ → ℂ} (hg : Integrable g circ) (a : ℤ) (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑ k ∈ range N, coef g (a + k) * z ^ k =
      cauchyInt (fun s => g s * expi (-a * s)) z -
        z ^ N * cauchyInt (fun s => g s * expi (-(a + N : ℝ) * s)) z := by
  have i1 := integrable_kernel (integrable_mul_expi hg (-a)) hz
  have i2 := (integrable_kernel (integrable_mul_expi hg (-(a + N : ℝ))) hz).const_mul (z ^ N)
  simp only [cauchyInt, coef]
  rw [← integral_const_mul, ← integral_sub i1 i2]
  have h1 : ∀ k ∈ range N, (∫ s, g s * expi (-((a + k : ℤ) * s)) ∂circ) * z ^ k =
      ∫ s, g s * expi (-((a + k : ℤ) * s)) * z ^ k ∂circ := fun k _ => (integral_mul_const _ _).symm
  rw [sum_congr rfl h1, ← integral_finsetSum _ fun k _ => ?_]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have hne := one_sub_ne_zero hz (norm_expi (-s))
    have h2 : ∀ k : ℕ, expi (-((a + k : ℤ) * s)) = expi (-a * s) * expi (-s) ^ k := fun k => by
      rw [← expi_natCast_mul, ← expi_add]
      congr 1
      push_cast
      ring
    have h3 : expi (-(a + N : ℝ) * s) = expi (-a * s) * expi (-s) ^ N := by
      rw [← expi_natCast_mul, ← expi_add]
      congr 1
      ring
    have h4 := geom_sum_mul (z * expi (-s)) N
    have h5 : ∑ k ∈ range N, g s * expi (-((a + k : ℤ) * s)) * z ^ k =
        g s * expi (-a * s) * ∑ k ∈ range N, (z * expi (-s)) ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [h2, mul_pow]
      ring
    simp only
    rw [h5, h3]
    have h6 : ∑ k ∈ range N, (z * expi (-s)) ^ k =
        (1 - (z * expi (-s)) ^ N) * (1 - z * expi (-s))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hne]
      linear_combination -h4
    rw [h6, mul_pow]
    ring
  · have := (integrable_mul_expi hg (-(a + k : ℤ))).mul_const (z ^ k)
    simpa only [neg_mul] using this

theorem sum_Ico_eq_range (a : ℤ) (N : ℕ) {A : Type*} [AddCommMonoid A] (F : ℤ → A) :
    ∑ n ∈ Ico a (a + N), F n = ∑ k ∈ range N, F (a + k) := by
  symm
  refine sum_bij (fun (k : ℕ) _ => a + (k : ℤ)) ?_ ?_ ?_ fun _ _ => rfl
  · intro k hk
    rw [mem_range] at hk
    rw [mem_Ico]
    omega
  · intro k _ k' _ h
    simpa using h
  · intro n hn
    rw [mem_Ico] at hn
    exact ⟨(n - a).toNat, by rw [mem_range]; omega, by omega⟩

/-- **The weak type estimate** for the partial sums over intervals. -/
theorem weak_specSum {g : ℝ → ℂ} (hg : Integrable g circ) (a b : ℤ) {l : ℝ} (hl : 0 < l) :
    l * circ.real {t | l ≤ ‖specSum (Ico a b) g t‖} ≤ 64 * ∫ s, ‖g s‖ ∂circ := by
  have hN0 : 0 ≤ ∫ s, ‖g s‖ ∂circ := integral_nonneg fun s => norm_nonneg _
  rcases lt_or_ge b a with hab | hab
  · have : {t | l ≤ ‖specSum (Ico a b) g t‖} = ∅ := by
      ext t
      simp [specSum, Ico_eq_empty_of_le hab.le, hl]
    rw [this]
    simpa using hN0
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  -- the damped sums
  let D : ℝ → ℝ → ℂ := fun r t => ∑ k ∈ range N, coef g (a + k) * (r * expi t) ^ k
  have hnS : ∀ t, ‖specSum (Ico a (a + N)) g t‖ = ‖D 1 t‖ := fun t => by
    have : specSum (Ico a (a + N)) g t = expi (a * t) * D 1 t := by
      rw [specSum, sum_Ico_eq_range, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have : expi ((a + k : ℤ) * t) = expi (a * t) * expi t ^ k := by
        rw [← expi_natCast_mul, ← expi_add]
        congr 1
        push_cast
        ring
      rw [this, Complex.ofReal_one, one_mul]
      ring
    rw [this, norm_mul, norm_expi, one_mul]
  have hD : ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ m : ℝ, 0 < m →
      m * circ.real {t | m ≤ ‖D r t‖} ≤ 64 * ∫ s, ‖g s‖ ∂circ := by
    intro r hr0 hr m hm
    have hnorm : ∀ t, ‖(r * expi t : ℂ)‖ < 1 := fun t => by
      rw [norm_mul, norm_expi, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr
    have i : ∀ c : ℝ, ∫ s, ‖g s * expi (c * s)‖ ∂circ = ∫ s, ‖g s‖ ∂circ := fun c => by
      simp only [norm_mul, norm_expi, mul_one]
    have w1 := weak_cauchyInt (integrable_mul_expi hg (-a)) hr0 hr (l := m / 2) (by positivity)
    have w2 := weak_cauchyInt (integrable_mul_expi hg (-(a + N : ℝ))) hr0 hr (l := m / 2) (by positivity)
    rw [i] at w1 w2
    have hsub : {t | m ≤ ‖D r t‖} ⊆
        {t | m / 2 ≤ ‖cauchyInt (fun s => g s * expi (-a * s)) (r * expi t)‖} ∪
        {t | m / 2 ≤ ‖cauchyInt (fun s => g s * expi (-(a + N : ℝ) * s)) (r * expi t)‖} := by
      intro t ht
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
      have h1 : m ≤ ‖D r t‖ := ht
      simp only [D] at h1
      rw [abel_sum hg a N (hnorm t)] at h1
      have h2 := h1.trans (norm_sub_le _ _)
      have h3 : ‖(r * expi t : ℂ) ^ N * cauchyInt (fun s => g s * expi (-(a + N : ℝ) * s)) (r * expi t)‖ ≤
          ‖cauchyInt (fun s => g s * expi (-(a + N : ℝ) * s)) (r * expi t)‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hnorm t).le)
      linarith [hc.1, hc.2]
    have h4 := (measureReal_mono (μ := circ) hsub).trans (measureReal_union_le _ _)
    have h5 := mul_le_mul_of_nonneg_left h4 hm.le
    linarith
  -- the limit `r → 1`
  simp only [hnS]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  rcases le_or_gt l δ with hlδ | hlδ
  · have h1 : circ.real {t | l ≤ ‖D 1 t‖} ≤ 1 := measureReal_le_one
    nlinarith
  have hlim : Filter.Tendsto (fun r : ℝ => ∑ k ∈ range N, ‖coef g (a + k)‖ * (1 - r ^ k))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h1 : Continuous fun r : ℝ => ∑ k ∈ range N, ‖coef g (a + k)‖ * (1 - r ^ k) := by fun_prop
    have h2 := (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using h2
  have hev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT one_pos
  obtain ⟨r, hr1, hr2⟩ := ((hlim.eventually (gt_mem_nhds hδ)).and hev).exists
  have hdiff : ∀ t, ‖D 1 t‖ - δ ≤ ‖D r t‖ := fun t => by
    have h1 : ‖D 1 t - D r t‖ ≤ ∑ k ∈ range N, ‖coef g (a + k)‖ * (1 - r ^ k) := by
      simp only [D]
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => le_of_eq ?_)
      rw [← mul_sub, norm_mul, mul_pow, mul_pow, ← sub_mul, norm_mul, norm_pow, norm_expi, one_pow,
        mul_one, Complex.ofReal_one, one_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
      linarith [pow_le_one₀ (n := k) hr2.1.le hr2.2.le]
    have h2 := norm_sub_norm_le (D 1 t) (D r t)
    linarith
  have h1 := hD r hr2.1.le hr2.2 (l - δ) (by linarith)
  have h2 : circ.real {t | l ≤ ‖D 1 t‖} ≤ circ.real {t | l - δ ≤ ‖D r t‖} :=
    measureReal_mono fun t (ht : l ≤ ‖D 1 t‖) => show l - δ ≤ ‖D r t‖ by linarith [hdiff t]
  have h3 : circ.real {t | l ≤ ‖D 1 t‖} ≤ 1 := measureReal_le_one
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ l - δ)
  nlinarith

end SteinAndFourier
