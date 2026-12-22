import Mathlib

/-!
# Uniform signs

Averages over the finite cube of signs `ι → Bool` with the uniform probability.
-/

open Finset

namespace SteinAndFourier

/-- The sign `1` or `-1` attached to a truth value. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := by simp [sgn]
@[simp] theorem sgn_false : sgn false = -1 := by simp [sgn]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp

theorem sgn_beq (a b : Bool) : sgn (a == b) = sgn a * sgn b := by cases a <;> cases b <;> simp

/-- The average of a real function over the uniform cube of signs. -/
noncomputable def signAvg {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → Bool) → ℝ) : ℝ :=
  (∑ s, F s) / 2 ^ Fintype.card ι

/-- The average of a vector-valued function over the uniform cube of signs. -/
noncomputable def signMean {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [AddCommGroup X] [Module ℝ X]
    (F : (ι → Bool) → X) : X :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s, F s

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem signAvg_mono {F G : (ι → Bool) → ℝ} (h : ∀ s, F s ≤ G s) : signAvg F ≤ signAvg G := by
  unfold signAvg
  gcongr
  exact h _

theorem signAvg_nonneg {F : (ι → Bool) → ℝ} (h : ∀ s, 0 ≤ F s) : 0 ≤ signAvg F :=
  div_nonneg (sum_nonneg fun s _ => h s) (by positivity)

theorem signAvg_const (c : ℝ) : signAvg (fun _ : ι → Bool => c) = c := by
  simp [signAvg]

theorem signAvg_add (F G : (ι → Bool) → ℝ) :
    signAvg (fun s => F s + G s) = signAvg F + signAvg G := by
  simp [signAvg, sum_add_distrib, add_div]

theorem signAvg_mul_left (c : ℝ) (F : (ι → Bool) → ℝ) :
    signAvg (fun s => c * F s) = c * signAvg F := by
  simp [signAvg, ← mul_sum, mul_div_assoc]

theorem signAvg_equiv (e : (ι → Bool) ≃ (κ → Bool)) (F : (κ → Bool) → ℝ) :
    signAvg (fun s => F (e s)) = signAvg F := by
  have hc : (2 : ℝ) ^ Fintype.card ι = 2 ^ Fintype.card κ := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fun, Fintype.card_bool] at this
    exact_mod_cast this
  unfold signAvg
  rw [hc, e.sum_comp]

/-- Multiplication of all signs by a fixed vector of signs. -/
def twist (c : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun s i := s i == c i
  invFun s i := s i == c i
  left_inv s := by
    ext i
    change ((s i == c i) == c i) = s i
    cases s i <;> cases c i <;> rfl
  right_inv s := by
    ext i
    change ((s i == c i) == c i) = s i
    cases s i <;> cases c i <;> rfl

theorem signAvg_twist (c : ι → Bool) (F : (ι → Bool) → ℝ) :
    signAvg (fun s => F (fun i => s i == c i)) = signAvg F :=
  signAvg_equiv (twist c) F

theorem signMean_twist {X : Type*} [AddCommGroup X] [Module ℝ X] (c : ι → Bool) (F : (ι → Bool) → X) :
    signMean (fun s => F (fun i => s i == c i)) = signMean F := by
  unfold signMean
  rw [← (twist c).sum_comp F]
  rfl

theorem signMean_add {X : Type*} [AddCommGroup X] [Module ℝ X] (F G : (ι → Bool) → X) :
    signMean (fun s => F s + G s) = signMean F + signMean G := by
  simp [signMean, sum_add_distrib]

/-- Convexity of the power function for averages of vectors over the signs. -/
theorem norm_signMean_rpow_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ}
    (hp : 1 ≤ p) (F : (ι → Bool) → X) :
    ‖signMean F‖ ^ p ≤ signAvg (fun s => ‖F s‖ ^ p) := by
  have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have h1 : ‖signMean F‖ ≤ ∑ s, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ‖F s‖ := by
    unfold signMean
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_sum]
    gcongr
    exact norm_sum_le _ _
  calc ‖signMean F‖ ^ p ≤ (∑ s, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ‖F s‖) ^ p := by gcongr
    _ ≤ ∑ s, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ‖F s‖ ^ p := by
        apply Real.rpow_arith_mean_le_arith_mean_rpow _ _ _ (fun _ _ => by positivity) _
          (fun _ _ => norm_nonneg _) hp
        simp [h2.ne']
    _ = _ := by simp [signAvg, ← mul_sum, div_eq_inv_mul]

/-- The mean of the product of two sign coordinates. -/
theorem signMean_sgn_mul {X : Type*} [AddCommGroup X] [Module ℝ X] (i j : ι) (x : X) :
    signMean (fun s : ι → Bool => (sgn (s i) * sgn (s j)) • x) = if i = j then x else 0 := by
  split_ifs with h
  · subst h
    simp only [sgn_mul_self, one_smul, signMean, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp
  · have := signMean_twist (fun k => decide (k ≠ i)) (fun s : ι → Bool => (sgn (s i) * sgn (s j)) • x)
    have h' : ¬ j = i := fun h1 => h h1.symm
    simp only [sgn_beq, ne_eq, not_true_eq_false, decide_false, sgn_false, h', not_false_eq_true,
      decide_true, sgn_true, mul_neg, mul_one, neg_mul, neg_smul] at this
    have h3 : signMean (fun s : ι → Bool => -((sgn (s i) * sgn (s j)) • x)) =
        - signMean (fun s : ι → Bool => (sgn (s i) * sgn (s j)) • x) := by
      simp [signMean]
    rw [h3] at this
    generalize signMean (fun s : ι → Bool => (sgn (s i) * sgn (s j)) • x) = y at this
    have h4 : (2 : ℝ) • y = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← this]
      exact neg_add_cancel y
    calc y = (2 : ℝ)⁻¹ • ((2 : ℝ) • y) := by rw [smul_smul]; norm_num
      _ = 0 := by rw [h4, smul_zero]

theorem signAvg_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    signAvg F = (signAvg (fun s => F (Fin.cons true s)) + signAvg fun s => F (Fin.cons false s)) / 2 := by
  unfold signAvg
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fintype.sum_bool, Fintype.card_fin, pow_succ]
  field_simp

end

end SteinAndFourier
