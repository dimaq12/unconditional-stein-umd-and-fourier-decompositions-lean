import SteinAndFourier.Inequalities

/-!
# Burkholder's inequality for differentially subordinate martingales in Hilbert spaces

The function `psi p u v = (u + v) ^ p - p u (u + v) ^ (p - 1)` is, up to a positive factor, the function
of Burkholder. It is evaluated at `u = √(‖x‖² + δ²)`, `v = √(‖y‖² + δ²)`, so that no singularities occur.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace SteinAndFourier

/-! ### One real variable -/

/-- Burkholder's function in the variables `u = |x|`, `v = |y|`. -/
noncomputable def psi (p u v : ℝ) : ℝ := (u + v) ^ p - p * u * (u + v) ^ (p - 1)

/-- The first derivative of `psi` along a line, in terms of `u`, `v`, `a = u u'`, `b = v v'`. -/
noncomputable def psiDeriv (p u v a b : ℝ) : ℝ :=
  p * (u + v) ^ (p - 2) * (b - (p - 2) * u * b / v - (p - 1) * a)

theorem hasDerivAt_sqrt_quadratic {A B C t : ℝ} (h : 0 < A + 2 * B * t + C * t ^ 2) :
    HasDerivAt (fun t : ℝ => √(A + 2 * B * t + C * t ^ 2))
      ((B + C * t) / √(A + 2 * B * t + C * t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => A + 2 * B * t + C * t ^ 2) (2 * B + C * (2 * t)) t := by
    have := (((hasDerivAt_id t).const_mul (2 * B)).const_add A).fun_add
      ((hasDerivAt_pow 2 t).const_mul C)
    simpa using this
  convert h1.sqrt h.ne' using 1
  field_simp

section line
variable {p A B C A' B' C' : ℝ}

theorem hasDerivAt_psi_line {t : ℝ} (h : 0 < A + 2 * B * t + C * t ^ 2)
    (h' : 0 < A' + 2 * B' * t + C' * t ^ 2) :
    HasDerivAt (fun t : ℝ => psi p (√(A + 2 * B * t + C * t ^ 2)) (√(A' + 2 * B' * t + C' * t ^ 2)))
      (psiDeriv p (√(A + 2 * B * t + C * t ^ 2)) (√(A' + 2 * B' * t + C' * t ^ 2))
        (B + C * t) (B' + C' * t)) t := by
  have hu := hasDerivAt_sqrt_quadratic h
  have hv := hasDerivAt_sqrt_quadratic h'
  have hu0 : 0 < √(A + 2 * B * t + C * t ^ 2) := Real.sqrt_pos.mpr h
  have hv0 : 0 < √(A' + 2 * B' * t + C' * t ^ 2) := Real.sqrt_pos.mpr h'
  have hw := hu.add hv
  have hw0 : 0 < √(A + 2 * B * t + C * t ^ 2) + √(A' + 2 * B' * t + C' * t ^ 2) := add_pos hu0 hv0
  have h1 := hw.rpow_const (p := p) (Or.inl hw0.ne')
  have h2 := hw.rpow_const (p := p - 1) (Or.inl hw0.ne')
  have h3 := h1.sub ((hu.const_mul p).mul h2)
  refine h3.congr_deriv ?_
  simp only [Pi.add_apply]
  generalize √(A + 2 * B * t + C * t ^ 2) = u at *
  generalize √(A' + 2 * B' * t + C' * t ^ 2) = v at *
  have e1 : (u + v) ^ (p - 1) = (u + v) ^ (p - 2) * (u + v) := by
    rw [← Real.rpow_add_one hw0.ne']; congr 1; ring
  have e2 : p - 1 - 1 = p - 2 := by ring
  rw [e1, e2, psiDeriv]
  field_simp
  ring

/-- The second derivative along a line. -/
theorem hasDerivAt_psiDeriv_line {t : ℝ} (h : 0 < A + 2 * B * t + C * t ^ 2)
    (h' : 0 < A' + 2 * B' * t + C' * t ^ 2) :
    HasDerivAt (fun t : ℝ => psiDeriv p (√(A + 2 * B * t + C * t ^ 2)) (√(A' + 2 * B' * t + C' * t ^ 2))
        (B + C * t) (B' + C' * t))
      (p * (√(A + 2 * B * t + C * t ^ 2) + √(A' + 2 * B' * t + C' * t ^ 2)) ^ (p - 3) *
        ((p - 1) * (√(A + 2 * B * t + C * t ^ 2) + √(A' + 2 * B' * t + C' * t ^ 2)) * (C' - C)
          - (p - 1) * (p - 2) * √(A + 2 * B * t + C * t ^ 2) *
            ((B + C * t) / √(A + 2 * B * t + C * t ^ 2) +
              (B' + C' * t) / √(A' + 2 * B' * t + C' * t ^ 2)) ^ 2
          - (p - 2) * (√(A + 2 * B * t + C * t ^ 2) + √(A' + 2 * B' * t + C' * t ^ 2)) ^ 2 *
            ((C' * √(A' + 2 * B' * t + C' * t ^ 2) ^ 2 - (B' + C' * t) ^ 2) /
              √(A' + 2 * B' * t + C' * t ^ 2) ^ 3))) t := by
  have hu := hasDerivAt_sqrt_quadratic h
  have hv := hasDerivAt_sqrt_quadratic h'
  have hu0 : 0 < √(A + 2 * B * t + C * t ^ 2) := Real.sqrt_pos.mpr h
  have hv0 : 0 < √(A' + 2 * B' * t + C' * t ^ 2) := Real.sqrt_pos.mpr h'
  have hw := hu.add hv
  have hw0 : 0 < √(A + 2 * B * t + C * t ^ 2) + √(A' + 2 * B' * t + C' * t ^ 2) := add_pos hu0 hv0
  have h1 := (hw.rpow_const (p := p - 2) (Or.inl hw0.ne')).const_mul p
  have ha : HasDerivAt (fun t : ℝ => B + C * t) C t := by
    simpa using ((hasDerivAt_id t).const_mul C).const_add B
  have hb : HasDerivAt (fun t : ℝ => B' + C' * t) C' t := by
    simpa using ((hasDerivAt_id t).const_mul C').const_add B'
  have h2 := (hb.sub (((hu.const_mul (p - 2)).mul hb).div hv hv0.ne')).sub (ha.const_mul (p - 1))
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  generalize √(A + 2 * B * t + C * t ^ 2) = u at *
  generalize √(A' + 2 * B' * t + C' * t ^ 2) = v at *
  generalize B + C * t = a at *
  generalize B' + C' * t = b at *
  have e1 : (u + v) ^ (p - 2) = (u + v) ^ (p - 3) * (u + v) := by
    rw [← Real.rpow_add_one hw0.ne']; congr 1; ring
  have e2 : p - 2 - 1 = p - 3 := by ring
  rw [e1, e2]
  field_simp
  ring

/-- Tangent inequality for `p ≥ 2`. -/
theorem psi_line_le (hp : 2 ≤ p) (hC : C' ≤ C) (h : ∀ t, 0 < A + 2 * B * t + C * t ^ 2)
    (h' : ∀ t, 0 < A' + 2 * B' * t + C' * t ^ 2)
    (hcs : ∀ t, (B' + C' * t) ^ 2 ≤ C' * (A' + 2 * B' * t + C' * t ^ 2)) :
    psi p (√(A + 2 * B + C)) (√(A' + 2 * B' + C')) ≤
      psi p (√A) (√A') + psiDeriv p (√A) (√A') B B' := by
  set f := fun t : ℝ => psi p (√(A + 2 * B * t + C * t ^ 2)) (√(A' + 2 * B' * t + C' * t ^ 2)) with hf
  set g := fun t : ℝ => psiDeriv p (√(A + 2 * B * t + C * t ^ 2)) (√(A' + 2 * B' * t + C' * t ^ 2))
        (B + C * t) (B' + C' * t) with hg
  have h1 : ∀ t, HasDerivAt f (g t) t := fun t => hasDerivAt_psi_line (h t) (h' t)
  have h2 := fun t => hasDerivAt_psiDeriv_line (p := p) (h t) (h' t)
  have h3 : Antitone g := by
    refine antitone_of_deriv_nonpos (fun t => (h2 t).differentiableAt) fun t => ?_
    rw [(h2 t).deriv]
    have hu0 : 0 < √(A + 2 * B * t + C * t ^ 2) := Real.sqrt_pos.mpr (h t)
    have hv0 : 0 < √(A' + 2 * B' * t + C' * t ^ 2) := Real.sqrt_pos.mpr (h' t)
    have hq : 0 ≤ C' * √(A' + 2 * B' * t + C' * t ^ 2) ^ 2 - (B' + C' * t) ^ 2 := by
      rw [Real.sq_sqrt (h' t).le]; linarith [hcs t]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have a1 : (p - 1) * (√(A + 2 * B * t + C * t ^ 2) + √(A' + 2 * B' * t + C' * t ^ 2)) * (C' - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by positivity)) (by linarith)
    have a2 : 0 ≤ (p - 1) * (p - 2) * √(A + 2 * B * t + C * t ^ 2) *
            ((B + C * t) / √(A + 2 * B * t + C * t ^ 2) +
              (B' + C' * t) / √(A' + 2 * B' * t + C' * t ^ 2)) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hu0.le) (sq_nonneg _)
    have a3 : 0 ≤ (p - 2) * (√(A + 2 * B * t + C * t ^ 2) + √(A' + 2 * B' * t + C' * t ^ 2)) ^ 2 *
            ((C' * √(A' + 2 * B' * t + C' * t ^ 2) ^ 2 - (B' + C' * t) ^ 2) /
              √(A' + 2 * B' * t + C' * t ^ 2) ^ 3) :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (div_nonneg hq (by positivity))
    linarith
  obtain ⟨c, hc, hc2⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t _ => (h1 t).continuousAt.continuousWithinAt) (fun t _ => h1 t)
  have h4 : g c ≤ g 0 := h3 hc.1.le
  have h5 : f 1 ≤ f 0 + g 0 := by
    rw [hc2] at h4; linarith
  simpa [hf, hg] using h5

/-- Tangent inequality for `1 ≤ p ≤ 2`. -/
theorem le_psi_line (hp1 : 1 ≤ p) (hp : p ≤ 2) (hC : C ≤ C') (h : ∀ t, 0 < A + 2 * B * t + C * t ^ 2)
    (h' : ∀ t, 0 < A' + 2 * B' * t + C' * t ^ 2)
    (hcs : ∀ t, (B' + C' * t) ^ 2 ≤ C' * (A' + 2 * B' * t + C' * t ^ 2)) :
    psi p (√A) (√A') + psiDeriv p (√A) (√A') B B' ≤
      psi p (√(A + 2 * B + C)) (√(A' + 2 * B' + C')) := by
  set f := fun t : ℝ => psi p (√(A + 2 * B * t + C * t ^ 2)) (√(A' + 2 * B' * t + C' * t ^ 2)) with hf
  set g := fun t : ℝ => psiDeriv p (√(A + 2 * B * t + C * t ^ 2)) (√(A' + 2 * B' * t + C' * t ^ 2))
        (B + C * t) (B' + C' * t) with hg
  have h1 : ∀ t, HasDerivAt f (g t) t := fun t => hasDerivAt_psi_line (h t) (h' t)
  have h2 := fun t => hasDerivAt_psiDeriv_line (p := p) (h t) (h' t)
  have h3 : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t => (h2 t).differentiableAt) fun t => ?_
    rw [(h2 t).deriv]
    have hu0 : 0 < √(A + 2 * B * t + C * t ^ 2) := Real.sqrt_pos.mpr (h t)
    have hv0 : 0 < √(A' + 2 * B' * t + C' * t ^ 2) := Real.sqrt_pos.mpr (h' t)
    have hq : 0 ≤ C' * √(A' + 2 * B' * t + C' * t ^ 2) ^ 2 - (B' + C' * t) ^ 2 := by
      rw [Real.sq_sqrt (h' t).le]; linarith [hcs t]
    refine mul_nonneg (by positivity) ?_
    have a1 : 0 ≤ (p - 1) * (√(A + 2 * B * t + C * t ^ 2) + √(A' + 2 * B' * t + C' * t ^ 2)) * (C' - C) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
    have a2 : (p - 1) * (p - 2) * √(A + 2 * B * t + C * t ^ 2) *
            ((B + C * t) / √(A + 2 * B * t + C * t ^ 2) +
              (B' + C' * t) / √(A' + 2 * B' * t + C' * t ^ 2)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hu0.le) (sq_nonneg _)
    have a3 : (p - 2) * (√(A + 2 * B * t + C * t ^ 2) + √(A' + 2 * B' * t + C' * t ^ 2)) ^ 2 *
            ((C' * √(A' + 2 * B' * t + C' * t ^ 2) ^ 2 - (B' + C' * t) ^ 2) /
              √(A' + 2 * B' * t + C' * t ^ 2) ^ 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        (div_nonneg hq (by positivity))
    linarith
  obtain ⟨c, hc, hc2⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t _ => (h1 t).continuousAt.continuousWithinAt) (fun t _ => h1 t)
  have h4 : g 0 ≤ g c := h3 hc.1.le
  have h5 : f 0 + g 0 ≤ f 1 := by
    rw [hc2] at h4; linarith
  simpa [hf, hg] using h5

end line

/-! ### The pointwise majorant -/

theorem one_add_le_rpow {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : 1 + y ≤ (1 + 1 / y) ^ y := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - y) (w₂ := y) (p₁ := 1 + y) (p₂ := y)
    (by linarith) hy.le (by linarith) hy.le (by ring)
  have h2 : (1 - y) * (1 + y) + y * y = 1 := by ring
  rw [h2] at h1
  have h3 : 1 + 1 / y = (1 + y) / y := by field_simp; ring
  rw [h3, Real.div_rpow (by linarith) hy.le, le_div_iff₀ (by positivity)]
  have h4 : (1 + y) = (1 + y) ^ (1 - y) * (1 + y) ^ y := by
    rw [← Real.rpow_add (by linarith)]; simp
  calc (1 + y) * y ^ y = ((1 + y) ^ (1 - y) * y ^ y) * (1 + y) ^ y := by
        nth_rewrite 1 [h4]; ring
    _ ≤ 1 * (1 + y) ^ y := by gcongr
    _ = _ := one_mul _

theorem rpow_le_one_add {r : ℝ} (hr : 1 ≤ r) : (1 + 1 / r) ^ r ≤ 1 + r := by
  have hr0 : 0 < r := by linarith
  have h1 := one_add_le_rpow (y := 1 / r) (by positivity) (by rw [div_le_one hr0]; exact hr)
  rw [one_div_one_div] at h1
  calc (1 + 1 / r) ^ r ≤ ((1 + r) ^ (1 / r)) ^ r := by gcongr
    _ = 1 + r := by
        rw [← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hr0.ne', Real.rpow_one]

/-- The auxiliary function `(1 + t) ^ r + r (1 - r t) ^ r` compared with its value at `0`, `r ≥ 1`. -/
theorem aux_sum_le {r t : ℝ} (hr : 1 ≤ r) (h0 : 0 ≤ t) (h1 : r * t ≤ 1) :
    (1 + t) ^ r + r * (1 - r * t) ^ r ≤ r + 1 := by
  have hr0 : 0 < r := by linarith
  have hc := (convexOn_rpow hr).2
  have a1 := hc (x := 1) (y := 1 + 1 / r) (by simp) (by simp; positivity)
    (a := 1 - r * t) (b := r * t) (by linarith) (by positivity) (by ring)
  have a2 := hc (x := 1) (y := 0) (by simp) (by simp)
    (a := 1 - r * t) (b := r * t) (by linarith) (by positivity) (by ring)
  have e1 : (1 - r * t) • (1 : ℝ) + (r * t) • (1 + 1 / r) = 1 + t := by
    simp only [smul_eq_mul]; field_simp; ring
  have e2 : (1 - r * t) • (1 : ℝ) + (r * t) • (0 : ℝ) = 1 - r * t := by simp
  simp only [e1] at a1
  simp only [e2] at a2
  simp only [smul_eq_mul, Real.one_rpow, Real.zero_rpow hr0.ne'] at a1 a2
  have a3 := rpow_le_one_add hr
  have a4 : r * t * (1 + 1 / r) ^ r ≤ r * t * (1 + r) := by gcongr
  nlinarith

theorem le_aux_sum {r t : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (h0 : 0 ≤ t) (h1 : r * t ≤ 1) :
    r + 1 ≤ (1 + t) ^ r + r * (1 - r * t) ^ r := by
  have hc := (Real.concaveOn_rpow hr0.le hr).2
  have a1 := hc (x := 1) (y := 1 + 1 / r) (by simp) (by simp; positivity)
    (a := 1 - r * t) (b := r * t) (by linarith) (by positivity) (by ring)
  have a2 := hc (x := 1) (y := 0) (by simp) (by simp)
    (a := 1 - r * t) (b := r * t) (by linarith) (by positivity) (by ring)
  have e1 : (1 - r * t) • (1 : ℝ) + (r * t) • (1 + 1 / r) = 1 + t := by
    simp only [smul_eq_mul]; field_simp; ring
  have e2 : (1 - r * t) • (1 : ℝ) + (r * t) • (0 : ℝ) = 1 - r * t := by simp
  simp only [e1] at a1
  simp only [e2] at a2
  simp only [smul_eq_mul, Real.one_rpow, Real.zero_rpow hr0.ne'] at a1 a2
  have a3 := one_add_le_rpow hr0 hr
  have a4 : r * t * (1 + r) ≤ r * t * (1 + 1 / r) ^ r := by gcongr
  nlinarith

theorem le_aux_sum_neg {r t : ℝ} (hr : 1 ≤ r) (h0 : -1 ≤ t) (h1 : t ≤ 0) :
    r + 1 ≤ (1 + t) ^ r + r * (1 - r * t) ^ r := by
  have a1 := one_add_mul_self_le_rpow_one_add h0 hr
  have a2 := one_add_mul_self_le_rpow_one_add (s := -(r * t)) (by nlinarith) hr
  rw [← sub_eq_add_neg] at a2
  have a3 : r * (1 + r * -(r * t)) ≤ r * (1 - r * t) ^ r := by gcongr
  nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ -t))
    (by nlinarith : (0 : ℝ) ≤ r ^ 2 - 1)]

theorem aux_sum_le_neg {r t : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (h0 : -1 ≤ t) (h1 : t ≤ 0) :
    (1 + t) ^ r + r * (1 - r * t) ^ r ≤ r + 1 := by
  have a1 := rpow_one_add_le_one_add_mul_self h0 hr0.le hr
  have a2 := rpow_one_add_le_one_add_mul_self (s := -(r * t)) (by nlinarith) hr0.le hr
  rw [← sub_eq_add_neg] at a2
  have a3 : r * (1 - r * t) ^ r ≤ r * (1 + r * -(r * t)) := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hr0.le (by linarith : 0 ≤ -t))
    (by nlinarith : (0 : ℝ) ≤ 1 - r ^ 2)]

/-- The function whose sign gives the majorant. -/
noncomputable def gap (r t : ℝ) : ℝ := (r + 1) ^ 2 * t - (1 + t) ^ (r + 1) + (1 - r * t) ^ (r + 1)

theorem hasDerivAt_gap {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (gap r) ((r + 1) * (r + 1 - ((1 + t) ^ r + r * (1 - r * t) ^ r))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => 1 - r * t) (-r) t := by
    simpa using ((hasDerivAt_id t).const_mul r).const_sub 1
  have h3 := h1.rpow_const (p := r + 1) (Or.inr (by linarith))
  have h4 := h2.rpow_const (p := r + 1) (Or.inr (by linarith))
  have h5 := (((hasDerivAt_id t).const_mul ((r + 1) ^ 2)).sub h3).add h4
  refine h5.congr_deriv ?_
  simp only [add_sub_cancel_right]
  ring

theorem gap_zero (r : ℝ) : gap r 0 = 0 := by simp [gap]

theorem gap_nonneg {r t : ℝ} (hr : 1 ≤ r) (h0 : -1 ≤ t) (h1 : r * t ≤ 1) : 0 ≤ gap r t := by
  have hr0 : 0 < r := by linarith
  have hcont : Continuous (gap r) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gap hr0.le t).continuousAt
  rcases le_total 0 t with ht | ht
  · have hm : MonotoneOn (gap r) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
        (fun x _ => (hasDerivAt_gap hr0.le x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_gap hr0.le x).deriv]
      have := aux_sum_le hr hx.1.le (by nlinarith [hx.2])
      exact mul_nonneg (by linarith) (by linarith)
    have := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    rwa [gap_zero] at this
  · have hm : AntitoneOn (gap r) (Set.Icc t 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
        (fun x _ => (hasDerivAt_gap hr0.le x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_gap hr0.le x).deriv]
      have := le_aux_sum_neg hr (h0.trans hx.1.le) hx.2.le
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    rwa [gap_zero] at this

theorem gap_nonpos {r t : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (h0 : -1 ≤ t) (h1 : r * t ≤ 1) : gap r t ≤ 0 := by
  have hcont : Continuous (gap r) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gap hr0.le t).continuousAt
  rcases le_total 0 t with ht | ht
  · have hm : AntitoneOn (gap r) (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
        (fun x _ => (hasDerivAt_gap hr0.le x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_gap hr0.le x).deriv]
      have := le_aux_sum hr0 hr hx.1.le (by nlinarith [hx.2])
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    rwa [gap_zero] at this
  · have hm : MonotoneOn (gap r) (Set.Icc t 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
        (fun x _ => (hasDerivAt_gap hr0.le x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_gap hr0.le x).deriv]
      have := aux_sum_le_neg hr0 hr (h0.trans hx.1.le) hx.2.le
      exact mul_nonneg (by linarith) (by linarith)
    have := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    rwa [gap_zero] at this

/-- The positive factor in the majorant. -/
noncomputable def burkholderFactor (p : ℝ) : ℝ := ((p - 1) / p) ^ p * (p ^ 2 / (p - 1))

theorem burkholderFactor_pos {p : ℝ} (hp : 1 < p) : 0 < burkholderFactor p := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < p := by linarith
  unfold burkholderFactor
  positivity

/-- The difference between the two sides of the majorant is a multiple of `gap`. -/
theorem majorant_identity {p u v : ℝ} (hp : 1 < p) (hu : 0 < u) (hv : 0 < v) :
    burkholderFactor p * psi p u v - (v ^ p - (p - 1) ^ p * u ^ p) =
      ((p - 1) / p * (u + v)) ^ p * gap (p - 1) (p * v / ((p - 1) * (u + v)) - 1) := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < p := by linarith
  have hw : 0 < u + v := by linarith
  have e1 : v = (p - 1) / p * (u + v) * (p * v / ((p - 1) * (u + v))) := by field_simp
  have e2 : (p - 1) * u = (p - 1) / p * (u + v) * (p * u / (u + v)) := by field_simp
  have e3 : 1 - (p - 1) * (p * v / ((p - 1) * (u + v)) - 1) = p * u / (u + v) := by
    field_simp; ring
  have e4 : psi p u v = (u + v) ^ p * (1 - p * u / (u + v)) := by
    have : (u + v) ^ p = (u + v) ^ (p - 1) * (u + v) := by
      rw [← Real.rpow_add_one hw.ne']; congr 1; ring
    rw [psi, this]; field_simp
  have e5 : v ^ p = ((p - 1) / p * (u + v)) ^ p * (p * v / ((p - 1) * (u + v))) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← e1]
  have e6 : (p - 1) ^ p * u ^ p = ((p - 1) / p * (u + v)) ^ p * (p * u / (u + v)) ^ p := by
    rw [← Real.mul_rpow h1.le hu.le, e2, Real.mul_rpow (by positivity) (by positivity)]
  rw [e5, e6, e4, gap, e3, burkholderFactor, Real.mul_rpow (x := (p - 1) / p) (by positivity) hw.le]
  simp only [sub_add_cancel, add_sub_cancel]
  field_simp
  ring

theorem majorant_ge_two {p u v : ℝ} (hp : 2 ≤ p) (hu : 0 < u) (hv : 0 < v) :
    v ^ p - (p - 1) ^ p * u ^ p ≤ burkholderFactor p * psi p u v := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < p := by linarith
  have h3 := majorant_identity (p := p) (by linarith) hu hv
  have h4 : 0 ≤ gap (p - 1) (p * v / ((p - 1) * (u + v)) - 1) := by
    apply gap_nonneg (by linarith)
    · have : 0 ≤ p * v / ((p - 1) * (u + v)) := by positivity
      linarith
    · have : 0 ≤ p * u / (u + v) := by positivity
      have e3 : (p - 1) * (p * v / ((p - 1) * (u + v)) - 1) = 1 - p * u / (u + v) := by
        field_simp; ring
      linarith
  have h5 := mul_nonneg (by positivity : 0 ≤ ((p - 1) / p * (u + v)) ^ p) h4
  linarith

theorem majorant_le_two {p u v : ℝ} (hp1 : 1 < p) (hp : p ≤ 2) (hu : 0 < u) (hv : 0 < v) :
    burkholderFactor p * psi p u v ≤ v ^ p - (p - 1) ^ p * u ^ p := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < p := by linarith
  have h3 := majorant_identity (p := p) hp1 hu hv
  have h4 : gap (p - 1) (p * v / ((p - 1) * (u + v)) - 1) ≤ 0 := by
    apply gap_nonpos h1 (by linarith)
    · have : 0 ≤ p * v / ((p - 1) * (u + v)) := by positivity
      linarith
    · have : 0 ≤ p * u / (u + v) := by positivity
      have e3 : (p - 1) * (p * v / ((p - 1) * (u + v)) - 1) = 1 - p * u / (u + v) := by
        field_simp; ring
      linarith
  have h5 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ((p - 1) / p * (u + v)) ^ p) h4
  linarith

/-! ### Vectors -/

section vectors
variable {H : Type*} [NormedAddCommGroup H]

/-- The regularised norm. -/
noncomputable def regNorm (δ : ℝ) (x : H) : ℝ := √(‖x‖ ^ 2 + δ ^ 2)

theorem regNorm_pos {δ : ℝ} (hδ : 0 < δ) (x : H) : 0 < regNorm δ x :=
  Real.sqrt_pos.mpr (by positivity)

theorem norm_le_regNorm (δ : ℝ) (x : H) : ‖x‖ ≤ regNorm δ x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])

theorem regNorm_le {δ : ℝ} (hδ : 0 < δ) (x : H) : regNorm δ x ≤ ‖x‖ + δ := by
  rw [regNorm, Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg x]

theorem regNorm_le_regNorm {δ : ℝ} {x y : H} (h : ‖x‖ ≤ ‖y‖) : regNorm δ x ≤ regNorm δ y := by
  unfold regNorm; gcongr

theorem continuous_regNorm (δ : ℝ) : Continuous (regNorm δ : H → ℝ) := by
  unfold regNorm; fun_prop

variable [InnerProductSpace ℝ H]

/-- The gradient of Burkholder's function in the first variable. -/
noncomputable def gradFst (p δ : ℝ) (x y : H) : H :=
  (-(p * (p - 1)) * (regNorm δ x + regNorm δ y) ^ (p - 2)) • x

/-- The gradient of Burkholder's function in the second variable. -/
noncomputable def gradSnd (p δ : ℝ) (x y : H) : H :=
  (p * (regNorm δ x + regNorm δ y) ^ (p - 2) * (1 - (p - 2) * regNorm δ x / regNorm δ y)) • y

theorem inner_grad (p δ : ℝ) (x y h k : H) :
    ⟪gradFst p δ x y, h⟫ + ⟪gradSnd p δ x y, k⟫ =
      psiDeriv p (regNorm δ x) (regNorm δ y) ⟪x, h⟫ ⟪y, k⟫ := by
  rw [gradFst, gradSnd, real_inner_smul_left, real_inner_smul_left, psiDeriv]
  ring

theorem quad_eq (δ : ℝ) (x h : H) (t : ℝ) :
    ‖x‖ ^ 2 + δ ^ 2 + 2 * ⟪x, h⟫ * t + ‖h‖ ^ 2 * t ^ 2 = ‖x + t • h‖ ^ 2 + δ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem quad_cs (δ : ℝ) (x h : H) (t : ℝ) :
    (⟪x, h⟫ + ‖h‖ ^ 2 * t) ^ 2 ≤ ‖h‖ ^ 2 * (‖x‖ ^ 2 + δ ^ 2 + 2 * ⟪x, h⟫ * t + ‖h‖ ^ 2 * t ^ 2) := by
  rw [quad_eq]
  have h1 : ⟪x, h⟫ + ‖h‖ ^ 2 * t = ⟪x + t • h, h⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have h2 := abs_real_inner_le_norm (x + t • h) h
  have h3 : ⟪x + t • h, h⟫ ^ 2 ≤ (‖x + t • h‖ * ‖h‖) ^ 2 := by
    rw [← sq_abs]; gcongr
  rw [h1]
  nlinarith [mul_nonneg (sq_nonneg ‖h‖) (sq_nonneg δ)]

theorem regNorm_add (δ : ℝ) (x h : H) :
    regNorm δ (x + h) = √(‖x‖ ^ 2 + δ ^ 2 + 2 * ⟪x, h⟫ + ‖h‖ ^ 2) := by
  have := quad_eq δ x h 1
  rw [regNorm]
  congr 1
  simp only [one_smul, mul_one, one_pow] at this
  exact this.symm

theorem psi_step_le {p δ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ) (x y h k : H) (hk : ‖k‖ ≤ ‖h‖) :
    psi p (regNorm δ (x + h)) (regNorm δ (y + k)) ≤
      psi p (regNorm δ x) (regNorm δ y) + (⟪gradFst p δ x y, h⟫ + ⟪gradSnd p δ x y, k⟫) := by
  rw [inner_grad, regNorm_add, regNorm_add]
  refine psi_line_le hp (by gcongr) (fun t => ?_) (fun t => ?_) (quad_cs δ y k)
  · rw [quad_eq]; positivity
  · rw [quad_eq]; positivity

theorem le_psi_step {p δ : ℝ} (hp1 : 1 ≤ p) (hp : p ≤ 2) (hδ : 0 < δ) (x y h k : H) (hk : ‖h‖ ≤ ‖k‖) :
    psi p (regNorm δ x) (regNorm δ y) + (⟪gradFst p δ x y, h⟫ + ⟪gradSnd p δ x y, k⟫) ≤
      psi p (regNorm δ (x + h)) (regNorm δ (y + k)) := by
  rw [inner_grad, regNorm_add, regNorm_add]
  refine le_psi_line hp1 hp (by gcongr) (fun t => ?_) (fun t => ?_) (quad_cs δ y k)
  · rw [quad_eq]; positivity
  · rw [quad_eq]; positivity

theorem rpow_mul_le_add {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ a ^ p + b ^ p := by
  have e : ∀ c : ℝ, 0 < c → c ^ p = c ^ (p - 1) * c := fun c hc => by
    rw [← Real.rpow_add_one hc.ne']; congr 1; ring
  rcases le_total b a with h | h
  · calc a ^ (p - 1) * b ≤ a ^ (p - 1) * a := by gcongr
      _ = a ^ p := (e a ha).symm
      _ ≤ _ := by linarith [Real.rpow_nonneg hb p]
  · calc a ^ (p - 1) * b ≤ b ^ (p - 1) * b := by gcongr
      _ = b ^ p := (e b (ha.trans_le h)).symm
      _ ≤ _ := by linarith [Real.rpow_nonneg ha.le p]

theorem norm_gradFst_le {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) (x y : H) :
    ‖gradFst p δ x y‖ ≤ p * (p - 1) * (regNorm δ x + regNorm δ y) ^ (p - 1) := by
  have hx := regNorm_pos hδ x
  have hy := regNorm_pos hδ y
  have hw : 0 < regNorm δ x + regNorm δ y := by positivity
  have hp0 : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
  have e1 : (regNorm δ x + regNorm δ y) ^ (p - 1) =
      (regNorm δ x + regNorm δ y) ^ (p - 2) * (regNorm δ x + regNorm δ y) := by
    rw [← Real.rpow_add_one hw.ne']; congr 1; ring
  rw [gradFst, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hp0,
    abs_of_nonneg (by positivity), e1, mul_assoc]
  gcongr
  linarith [norm_le_regNorm δ x]

theorem norm_gradSnd_le {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) (x y : H) :
    ‖gradSnd p δ x y‖ ≤ p * (1 + |p - 2|) * (regNorm δ x + regNorm δ y) ^ (p - 1) := by
  have hx := regNorm_pos hδ x
  have hy := regNorm_pos hδ y
  have hw : 0 < regNorm δ x + regNorm δ y := by positivity
  have hp0 : 0 ≤ p := by linarith
  have e1 : (regNorm δ x + regNorm δ y) ^ (p - 1) =
      (regNorm δ x + regNorm δ y) ^ (p - 2) * (regNorm δ x + regNorm δ y) := by
    rw [← Real.rpow_add_one hw.ne']; congr 1; ring
  have h1 : |1 - (p - 2) * regNorm δ x / regNorm δ y| * ‖y‖ ≤
      (1 + |p - 2|) * (regNorm δ x + regNorm δ y) := by
    have h2 : |1 - (p - 2) * regNorm δ x / regNorm δ y| ≤ 1 + |p - 2| * regNorm δ x / regNorm δ y := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_one, abs_div, abs_mul, abs_of_pos hx, abs_of_pos hy]
    calc _ ≤ (1 + |p - 2| * regNorm δ x / regNorm δ y) * regNorm δ y := by
          gcongr; exact norm_le_regNorm δ y
      _ = regNorm δ y + |p - 2| * regNorm δ x := by field_simp
      _ ≤ _ := by nlinarith [abs_nonneg (p - 2), mul_nonneg (abs_nonneg (p - 2)) hy.le]
  rw [gradSnd, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp0,
    abs_of_nonneg (by positivity : 0 ≤ (regNorm δ x + regNorm δ y) ^ (p - 2)), e1]
  calc _ = p * (regNorm δ x + regNorm δ y) ^ (p - 2) *
        (|1 - (p - 2) * regNorm δ x / regNorm δ y| * ‖y‖) := by ring
    _ ≤ p * (regNorm δ x + regNorm δ y) ^ (p - 2) *
        ((1 + |p - 2|) * (regNorm δ x + regNorm δ y)) := by gcongr
    _ = _ := by ring

theorem continuous_weight {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Continuous fun z : H × H => (regNorm δ z.1 + regNorm δ z.2) ^ r := by
  refine Continuous.rpow_const ?_ fun z => Or.inl ?_
  · exact ((continuous_regNorm δ).comp continuous_fst).add ((continuous_regNorm δ).comp continuous_snd)
  · exact (add_pos (regNorm_pos hδ z.1) (regNorm_pos hδ z.2)).ne'

theorem continuous_psi {p δ : ℝ} (hδ : 0 < δ) :
    Continuous fun z : H × H => psi p (regNorm δ z.1) (regNorm δ z.2) := by
  unfold psi
  exact (continuous_weight hδ p).sub
    ((continuous_const.mul ((continuous_regNorm δ).comp continuous_fst)).mul (continuous_weight hδ (p - 1)))

theorem continuous_gradFst {p δ : ℝ} (hδ : 0 < δ) :
    Continuous fun z : H × H => gradFst p δ z.1 z.2 := by
  unfold gradFst
  exact (continuous_const.mul (continuous_weight hδ (p - 2))).smul continuous_fst

theorem continuous_gradSnd {p δ : ℝ} (hδ : 0 < δ) :
    Continuous fun z : H × H => gradSnd p δ z.1 z.2 := by
  unfold gradSnd
  refine Continuous.smul ((continuous_const.mul (continuous_weight hδ (p - 2))).mul
    (continuous_const.sub (Continuous.div ?_ ?_ fun z => (regNorm_pos hδ z.2).ne'))) continuous_snd
  · exact continuous_const.mul ((continuous_regNorm δ).comp continuous_fst)
  · exact (continuous_regNorm δ).comp continuous_snd

end vectors

/-! ### Martingales -/

section martingale
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem integrable_weight {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) {x y : Ω → H}
    (hx : MemLp x (ENNReal.ofReal p) μ) (hy : MemLp y (ENNReal.ofReal p) μ) :
    Integrable (fun ω => (regNorm δ (x ω) + regNorm δ (y ω)) ^ p) μ := by
  have hp0 : 0 < p := by linarith
  have h1 : MemLp (fun ω => ‖x ω‖ + ‖y ω‖ + 2 * δ) (ENNReal.ofReal p) μ :=
    (hx.norm.add hy.norm).add (memLp_const _)
  have h2 : MemLp (fun ω => regNorm δ (x ω) + regNorm δ (y ω)) (ENNReal.ofReal p) μ := by
    refine h1.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((continuous_regNorm δ).comp_aestronglyMeasurable hx.aestronglyMeasurable).add
        ((continuous_regNorm δ).comp_aestronglyMeasurable hy.aestronglyMeasurable)
    · have h3 := regNorm_pos hδ (x ω)
      have h4 := regNorm_pos hδ (y ω)
      rw [Real.norm_of_nonneg (by positivity)]
      linarith [regNorm_le hδ (x ω), regNorm_le hδ (y ω)]
  have h3 := h2.integrable_norm_rpow (by simpa using hp0) (by simp)
  refine h3.congr (Filter.Eventually.of_forall fun ω => ?_)
  have h4 := regNorm_pos hδ (x ω)
  have h5 := regNorm_pos hδ (y ω)
  simp only [ENNReal.toReal_ofReal hp0.le]
  rw [Real.norm_of_nonneg (by positivity)]

theorem integrable_norm_rpow_of {p : ℝ} (hp : 0 < p) {E : Type*} [NormedAddCommGroup E] {x : Ω → E}
    (hx : MemLp x (ENNReal.ofReal p) μ) : Integrable (fun ω => ‖x ω‖ ^ p) μ := by
  have := hx.integrable_norm_rpow (by simpa using hp) (by simp)
  simpa only [ENNReal.toReal_ofReal hp.le] using this

theorem integrable_psi {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) {x y : Ω → H}
    (hx : MemLp x (ENNReal.ofReal p) μ) (hy : MemLp y (ENNReal.ofReal p) μ) :
    Integrable (fun ω => psi p (regNorm δ (x ω)) (regNorm δ (y ω))) μ := by
  have hgen : ∀ Ψ : H × H → ℝ, Continuous Ψ → AEStronglyMeasurable (fun ω => Ψ (x ω, y ω)) μ :=
    fun Ψ hΨ => hΨ.comp_aestronglyMeasurable (hx.aestronglyMeasurable.prodMk hy.aestronglyMeasurable)
  have hmeas := hgen _ (continuous_psi (H := H) (p := p) hδ)
  refine ((integrable_weight hp hδ hx hy).const_mul (1 + p)).mono' hmeas
    (Filter.Eventually.of_forall fun ω => ?_)
  have h4 := regNorm_pos hδ (x ω)
  have h5 := regNorm_pos hδ (y ω)
  set u := regNorm δ (x ω)
  set v := regNorm δ (y ω)
  have hw : 0 < u + v := by positivity
  have e1 : (u + v) ^ p = (u + v) ^ (p - 1) * (u + v) := by
    rw [← Real.rpow_add_one hw.ne']; congr 1; ring
  have h6 : 0 ≤ p * u * (u + v) ^ (p - 1) := by positivity
  have h7 : p * u * (u + v) ^ (p - 1) ≤ p * (u + v) ^ p := by
    rw [e1]
    have : 0 ≤ p * (u + v) ^ (p - 1) * v := by positivity
    linarith
  have h8 : 0 ≤ (u + v) ^ p := by positivity
  rw [psi, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

variable [CompleteSpace H]

/-- A product with a function measurable for the past is orthogonal to a martingale difference. -/
theorem integral_inner_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ m₀) {a h : Ω → H}
    (ha : AEStronglyMeasurable[m] a μ) (hh : Integrable h μ)
    (hah : Integrable (fun ω => ⟪a ω, h ω⟫) μ) (h0 : μ[h | m] =ᵐ[μ] 0) :
    ∫ ω, ⟪a ω, h ω⟫ ∂μ = 0 := by
  have h1 : μ[fun ω => ⟪a ω, h ω⟫ | m] =ᵐ[μ] fun ω => ⟪a ω, μ[h | m] ω⟫ :=
    condExp_bilin_of_aestronglyMeasurable_left (m := m) (μ := μ) (innerSL ℝ (E := H)) ha hah hh
  rw [← integral_condExp hm, integral_congr_ae h1]
  have h2 : (fun ω => ⟪a ω, μ[h | m] ω⟫) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [h0] with ω hω
    rw [hω]
    simp
  rw [integral_congr_ae h2, integral_zero]

theorem integral_grad {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {x y h k : Ω → H} (hx : MemLp x (ENNReal.ofReal p) μ) (hy : MemLp y (ENNReal.ofReal p) μ)
    (hh : MemLp h (ENNReal.ofReal p) μ) (hk : MemLp k (ENNReal.ofReal p) μ)
    (hxm : AEStronglyMeasurable[m] x μ) (hym : AEStronglyMeasurable[m] y μ)
    (hh0 : μ[h | m] =ᵐ[μ] 0) (hk0 : μ[k | m] =ᵐ[μ] 0) :
    Integrable (fun ω => ⟪gradFst p δ (x ω) (y ω), h ω⟫ + ⟪gradSnd p δ (x ω) (y ω), k ω⟫) μ ∧
      ∫ ω, (⟪gradFst p δ (x ω) (y ω), h ω⟫ + ⟪gradSnd p δ (x ω) (y ω), k ω⟫) ∂μ = 0 := by
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ENNReal) ≤ ENNReal.ofReal p := by simpa using hp
  have hW := integrable_weight hp hδ hx hy
  have gen : ∀ (G : H × H → H) (c : ℝ) (z : Ω → H), Continuous G → 0 ≤ c →
      (∀ ω, ‖G (x ω, y ω)‖ ≤ c * (regNorm δ (x ω) + regNorm δ (y ω)) ^ (p - 1)) →
      MemLp z (ENNReal.ofReal p) μ → μ[z | m] =ᵐ[μ] 0 →
      Integrable (fun ω => ⟪G (x ω, y ω), z ω⟫) μ ∧ ∫ ω, ⟪G (x ω, y ω), z ω⟫ ∂μ = 0 := by
    intro G c z hG hc hb hz hz0
    have hi : Integrable (fun ω => ⟪G (x ω, y ω), z ω⟫) μ := by
      refine ((hW.add (integrable_norm_rpow_of hp0 hz)).const_mul c).mono'
        ((hG.comp_aestronglyMeasurable (hx.aestronglyMeasurable.prodMk hy.aestronglyMeasurable)).inner hz.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => ?_)
      have h4 := regNorm_pos hδ (x ω)
      have h5 := regNorm_pos hδ (y ω)
      calc ‖⟪G (x ω, y ω), z ω⟫‖ ≤ ‖G (x ω, y ω)‖ * ‖z ω‖ := norm_inner_le_norm _ _
        _ ≤ (c * (regNorm δ (x ω) + regNorm δ (y ω)) ^ (p - 1)) * ‖z ω‖ := by gcongr; exact hb ω
        _ = c * ((regNorm δ (x ω) + regNorm δ (y ω)) ^ (p - 1) * ‖z ω‖) := by ring
        _ ≤ _ := by
            simp only [Pi.add_apply]
            gcongr
            exact rpow_mul_le_add hp (by positivity) (norm_nonneg _)
    refine ⟨hi, integral_inner_eq_zero hm ?_ (hz.integrable h1p) hi hz0⟩
    exact hG.comp_aestronglyMeasurable (hxm.prodMk hym)
  obtain ⟨i1, z1⟩ := gen (fun z => gradFst p δ z.1 z.2) (p * (p - 1)) h (continuous_gradFst hδ)
    (mul_nonneg (by linarith) (by linarith)) (fun ω => norm_gradFst_le hp hδ _ _) hh hh0
  obtain ⟨i2, z2⟩ := gen (fun z => gradSnd p δ z.1 z.2) (p * (1 + |p - 2|)) k (continuous_gradSnd hδ)
    (mul_nonneg (by linarith) (by positivity)) (fun ω => norm_gradSnd_le hp hδ _ _) hk hk0
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, z1, z2, add_zero]

variable {p : ℝ} {F : Filtration ℕ m₀} {f g : ℕ → Ω → H}

theorem psi_nonpos (hp : 2 ≤ p) {u v : ℝ} (hv : 0 < v) (h : v ≤ u) : psi p u v ≤ 0 := by
  have hw : 0 < u + v := by linarith
  have e : (u + v) ^ p = (u + v) ^ (p - 1) * (u + v) := by
    rw [← Real.rpow_add_one hw.ne']; congr 1; ring
  have h2 : 0 ≤ (u + v) ^ (p - 1) := by positivity
  rw [psi, e]
  nlinarith [mul_nonneg h2 (by nlinarith : (0 : ℝ) ≤ p * u - (u + v))]

theorem psi_nonneg (hp : p ≤ 2) {u v : ℝ} (hu : 0 < u) (h : u ≤ v) : 0 ≤ psi p u v := by
  have hw : 0 < u + v := by linarith
  have e : (u + v) ^ p = (u + v) ^ (p - 1) * (u + v) := by
    rw [← Real.rpow_add_one hw.ne']; congr 1; ring
  have h2 : 0 ≤ (u + v) ^ (p - 1) := by positivity
  rw [psi, e]
  nlinarith [mul_nonneg h2 (by nlinarith : (0 : ℝ) ≤ (u + v) - p * u)]

/-- For `p ≥ 2` the mean of Burkholder's function along a subordinate pair is nonpositive. -/
theorem integral_psi_nonpos (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) (hf : Martingale f F μ)
    (hg : Martingale g F μ) (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hgp : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ) (h0 : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ ≤ ‖f (n + 1) ω - f n ω‖) (n : ℕ) :
    ∫ ω, psi p (regNorm δ (f n ω)) (regNorm δ (g n ω)) ∂μ ≤ 0 := by
  have hp1 : 1 ≤ p := by linarith
  induction n with
  | zero =>
      refine integral_nonpos_of_ae ?_
      filter_upwards [h0] with ω hω
      exact psi_nonpos hp (regNorm_pos hδ _) (regNorm_le_regNorm hω)
  | succ n ih =>
      refine le_trans ?_ ih
      obtain ⟨hi, hz⟩ := integral_grad hp1 hδ (F.le n) (hfp n) (hgp n)
        ((hfp (n + 1)).sub (hfp n)) ((hgp (n + 1)).sub (hgp n))
        (hf.stronglyMeasurable n).aestronglyMeasurable (hg.stronglyMeasurable n).aestronglyMeasurable
        (condExp_increment hf n) (condExp_increment hg n)
      have hi1 := integrable_psi hp1 hδ (hfp n) (hgp n)
      have h1 := integral_mono_ae (integrable_psi hp1 hδ (hfp (n + 1)) (hgp (n + 1))) (hi1.add hi) (by
        filter_upwards [hsub n] with ω hω
        have := psi_step_le hp hδ (f n ω) (g n ω) _ _ hω
        simpa only [add_sub_cancel, Pi.add_apply, Pi.sub_apply] using this)
      rwa [integral_add' hi1 hi, hz, add_zero] at h1

/-- For `p ≤ 2` the mean of Burkholder's function along a subordinate pair, with the two martingales
exchanged, is nonnegative. -/
theorem integral_psi_nonneg (hp1 : 1 ≤ p) (hp : p ≤ 2) {δ : ℝ} (hδ : 0 < δ) (hf : Martingale f F μ)
    (hg : Martingale g F μ) (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hgp : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ) (h0 : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ ≤ ‖f (n + 1) ω - f n ω‖) (n : ℕ) :
    0 ≤ ∫ ω, psi p (regNorm δ (g n ω)) (regNorm δ (f n ω)) ∂μ := by
  induction n with
  | zero =>
      refine integral_nonneg_of_ae ?_
      filter_upwards [h0] with ω hω
      exact psi_nonneg hp (regNorm_pos hδ _) (regNorm_le_regNorm hω)
  | succ n ih =>
      refine ih.trans ?_
      obtain ⟨hi, hz⟩ := integral_grad hp1 hδ (F.le n) (hgp n) (hfp n)
        ((hgp (n + 1)).sub (hgp n)) ((hfp (n + 1)).sub (hfp n))
        (hg.stronglyMeasurable n).aestronglyMeasurable (hf.stronglyMeasurable n).aestronglyMeasurable
        (condExp_increment hg n) (condExp_increment hf n)
      have hi1 := integrable_psi hp1 hδ (hgp n) (hfp n)
      have h1 := integral_mono_ae (hi1.add hi) (integrable_psi hp1 hδ (hgp (n + 1)) (hfp (n + 1))) (by
        filter_upwards [hsub n] with ω hω
        have := le_psi_step hp1 hp hδ (g n ω) (f n ω) _ _ hω
        simpa only [add_sub_cancel, Pi.add_apply, Pi.sub_apply] using this)
      rwa [integral_add' hi1 hi, hz, add_zero] at h1

theorem integrable_regNorm_rpow {δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) {E : Type*} [NormedAddCommGroup E]
    {x : Ω → E} (hx : MemLp x (ENNReal.ofReal p) μ) : Integrable (fun ω => regNorm δ (x ω) ^ p) μ := by
  have hp0 : 0 < p := by linarith
  have h2 : MemLp (fun ω => regNorm δ (x ω)) (ENNReal.ofReal p) μ := by
    refine (hx.norm.add (memLp_const δ)).mono' ((continuous_regNorm δ).comp_aestronglyMeasurable hx.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (regNorm_pos hδ _).le]
    exact regNorm_le hδ _
  refine (integrable_norm_rpow_of hp0 h2).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_of_nonneg (regNorm_pos hδ (x ω)).le]

/-- The regularised `p`-th moment is close to the `p`-th moment. -/
theorem integral_regNorm_rpow_le {δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) {E : Type*} [NormedAddCommGroup E]
    {x : Ω → E} (hx : MemLp x (ENNReal.ofReal p) μ) :
    ∫ ω, regNorm δ (x ω) ^ p ∂μ ≤ (1 + δ) ^ (p - 1) * (∫ ω, ‖x ω‖ ^ p ∂μ + δ) := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < 1 + δ := by linarith
  have hpt : ∀ a : ℝ, 0 ≤ a → (a + δ) ^ p ≤ (1 + δ) ^ (p - 1) * (a ^ p + δ) := by
    intro a ha
    have hc := (convexOn_rpow hp).2
    replace hc := hc (x := a) (y := 1) ha (by simp) (a := 1 / (1 + δ)) (b := δ / (1 + δ))
      (by positivity) (by positivity) (by field_simp)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hc
    have e1 : a + δ = (1 + δ) * (1 / (1 + δ) * a + δ / (1 + δ)) := by field_simp
    have e2 : (1 + δ) ^ p = (1 + δ) ^ (p - 1) * (1 + δ) := by
      rw [← Real.rpow_add_one h1.ne']; congr 1; ring
    rw [e1, Real.mul_rpow h1.le (by positivity), e2]
    calc _ ≤ (1 + δ) ^ (p - 1) * (1 + δ) * (1 / (1 + δ) * a ^ p + δ / (1 + δ)) := by gcongr
      _ = _ := by field_simp
  calc ∫ ω, regNorm δ (x ω) ^ p ∂μ ≤ ∫ ω, (1 + δ) ^ (p - 1) * (‖x ω‖ ^ p + δ) ∂μ := by
        refine integral_mono (integrable_regNorm_rpow hp hδ hx)
          (((integrable_norm_rpow_of hp0 hx).add (integrable_const δ)).const_mul _) fun ω => ?_
        refine le_trans ?_ (hpt _ (norm_nonneg _))
        have := regNorm_pos hδ (x ω)
        gcongr
        exact regNorm_le hδ _
    _ = _ := by
        rw [integral_const_mul, integral_add (integrable_norm_rpow_of hp0 hx) (integrable_const δ)]
        simp

theorem integral_norm_rpow_le_regNorm {δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) {E : Type*} [NormedAddCommGroup E]
    {x : Ω → E} (hx : MemLp x (ENNReal.ofReal p) μ) :
    ∫ ω, ‖x ω‖ ^ p ∂μ ≤ ∫ ω, regNorm δ (x ω) ^ p ∂μ := by
  refine integral_mono (integrable_norm_rpow_of (by linarith) hx) (integrable_regNorm_rpow hp hδ hx)
    fun ω => ?_
  have := norm_le_regNorm δ (x ω)
  simp only
  gcongr

theorem le_of_forall_delta {a b c : ℝ} (h : ∀ δ : ℝ, 0 < δ → a ≤ c * ((1 + δ) ^ (p - 1) * (b + δ))) :
    a ≤ c * b := by
  have h1 : Filter.Tendsto (fun δ : ℝ => c * ((1 + δ) ^ (p - 1) * (b + δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c * ((1 + 0) ^ (p - 1) * (b + 0)))) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : ContinuousAt (fun δ : ℝ => c * ((1 + δ) ^ (p - 1) * (b + δ))) 0 := by
      refine continuousAt_const.mul (ContinuousAt.mul ?_ (continuousAt_const.add continuousAt_id))
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    exact this
  have h2 := ge_of_tendsto h1 (Filter.eventually_of_mem self_mem_nhdsWithin h)
  simpa using h2

/-- Burkholder's inequality for `p ≥ 2`. -/
theorem burkholder_ge_two (hp : 2 ≤ p) (hf : Martingale f F μ) (hg : Martingale g F μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (hgp : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ)
    (h0 : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ ≤ ‖f (n + 1) ω - f n ω‖) (n : ℕ) :
    ∫ ω, ‖g n ω‖ ^ p ∂μ ≤ (p - 1) ^ p * ∫ ω, ‖f n ω‖ ^ p ∂μ := by
  have hp1 : 1 ≤ p := by linarith
  refine le_of_forall_delta (p := p) fun δ hδ => ?_
  have h1 := integral_psi_nonpos hp hδ hf hg hfp hgp h0 hsub n
  have hiu := integrable_regNorm_rpow hp1 hδ (hfp n)
  have hiv := integrable_regNorm_rpow hp1 hδ (hgp n)
  have h3 := integral_mono (hiv.sub (hiu.const_mul ((p - 1) ^ p)))
    ((integrable_psi hp1 hδ (hfp n) (hgp n)).const_mul (burkholderFactor p))
    fun ω => majorant_ge_two hp (regNorm_pos hδ _) (regNorm_pos hδ _)
  rw [integral_sub' hiv (hiu.const_mul _), integral_const_mul, integral_const_mul] at h3
  have h4 := mul_nonpos_of_nonneg_of_nonpos (burkholderFactor_pos (by linarith : 1 < p)).le h1
  have h5 := integral_norm_rpow_le_regNorm hp1 hδ (hgp n)
  have h6 := mul_le_mul_of_nonneg_left (integral_regNorm_rpow_le hp1 hδ (hfp n))
    (Real.rpow_nonneg (by linarith : 0 ≤ p - 1) p)
  linarith

/-- Burkholder's inequality for `1 < p ≤ 2`. -/
theorem burkholder_le_two (hp1 : 1 < p) (hp : p ≤ 2) (hf : Martingale f F μ) (hg : Martingale g F μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (hgp : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ)
    (h0 : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ ≤ ‖f (n + 1) ω - f n ω‖) (n : ℕ) :
    (p - 1) ^ p * ∫ ω, ‖g n ω‖ ^ p ∂μ ≤ ∫ ω, ‖f n ω‖ ^ p ∂μ := by
  have hp1' : 1 ≤ p := hp1.le
  rw [← one_mul (∫ ω, ‖f n ω‖ ^ p ∂μ)]
  refine le_of_forall_delta (p := p) fun δ hδ => ?_
  rw [one_mul]
  have h1 := integral_psi_nonneg hp1' hp hδ hf hg hfp hgp h0 hsub n
  have hiu := integrable_regNorm_rpow hp1' hδ (hgp n)
  have hiv := integrable_regNorm_rpow hp1' hδ (hfp n)
  have h3 := integral_mono
    ((integrable_psi hp1' hδ (hgp n) (hfp n)).const_mul (burkholderFactor p))
    (hiv.sub (hiu.const_mul ((p - 1) ^ p)))
    fun ω => majorant_le_two hp1 hp (regNorm_pos hδ _) (regNorm_pos hδ _)
  rw [integral_sub' hiv (hiu.const_mul _), integral_const_mul, integral_const_mul] at h3
  have h4 := mul_nonneg (burkholderFactor_pos hp1).le h1
  have h5 := mul_le_mul_of_nonneg_left (integral_norm_rpow_le_regNorm hp1' hδ (hgp n))
    (Real.rpow_nonneg (by linarith : 0 ≤ p - 1) p)
  have h6 := integral_regNorm_rpow_le hp1' hδ (hfp n)
  linarith

/-- The constant `p* - 1 = max (p - 1) (1 / (p - 1))`. -/
noncomputable def burkholderConst (p : ℝ) : ℝ := max (p - 1) (1 / (p - 1))

theorem burkholderConst_nonneg (hp : 1 < p) : 0 ≤ burkholderConst p :=
  (by linarith : (0 : ℝ) ≤ p - 1).trans (le_max_left _ _)

/-- **Burkholder's inequality** for differentially subordinate martingales with values in a Hilbert
space, on an arbitrary filtered probability space, with the constant `p* - 1`. The initial values need
not vanish. -/
theorem burkholder_subordinate (hp : 1 < p) (hf : Martingale f F μ) (hg : Martingale g F μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (hgp : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ)
    (h0 : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hsub : ∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ ≤ ‖f (n + 1) ω - f n ω‖) (n : ℕ) :
    ∫ ω, ‖g n ω‖ ^ p ∂μ ≤ burkholderConst p ^ p * ∫ ω, ‖f n ω‖ ^ p ∂μ := by
  have hq : 0 < p - 1 := by linarith
  have hI : 0 ≤ ∫ ω, ‖f n ω‖ ^ p ∂μ := integral_nonneg fun ω => by positivity
  rcases le_total 2 p with h | h
  · refine (burkholder_ge_two h hf hg hfp hgp h0 hsub n).trans ?_
    gcongr
    exact le_max_left _ _
  · have h1 := burkholder_le_two hp h hf hg hfp hgp h0 hsub n
    have h2 : 0 < (p - 1) ^ p := by positivity
    calc ∫ ω, ‖g n ω‖ ^ p ∂μ ≤ (1 / (p - 1)) ^ p * ∫ ω, ‖f n ω‖ ^ p ∂μ := by
          rw [Real.div_rpow (by norm_num) hq.le, Real.one_rpow, one_div, inv_mul_eq_div,
            le_div_iff₀ h2]
          linarith
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

end martingale

/-- **Martingale transforms in Hilbert spaces.** They are bounded with constant `p* - 1`, for every
filtration and every real Hilbert space. -/
theorem hilbert_transformBound.{u, v} {p : ℝ} (hp : 1 < p) (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : TransformBound.{u, v} p H (burkholderConst p) := by
  intro Ω m₀ P _ 𝓕 f hf c hc n
  refine burkholder_subordinate hp hf.martingale (martingale_transform c hf.martingale) hf.moment
    (fun k => memLp_finsetSum _ fun j _ => ((hf.moment (j + 1)).sub (hf.moment j)).const_smul (c j))
    (Filter.Eventually.of_forall fun ω => ?_)
    (fun k => Filter.Eventually.of_forall fun ω => ?_) n
  · simp [transform]
  · simp only [transform, sum_range_succ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc k)

/-- The same bound, with the same constant, for a complex Hilbert space. -/
theorem hilbert_transformBound_complex.{u, v} {p : ℝ} (hp : 1 < p) (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : TransformBound.{u, v} p H (burkholderConst p) :=
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  hilbert_transformBound hp H

end SteinAndFourier
