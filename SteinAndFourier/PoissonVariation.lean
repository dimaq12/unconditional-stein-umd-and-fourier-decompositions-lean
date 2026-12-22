import Mathlib

/-!
# The variation of the reciprocal Poisson windows

For `n ≥ 2` and `n - √n ≤ m ≤ n` let `b (n, m)` be the sum of `n ^ k / k!` over the integers
`m - √n ≤ k ≤ m - 1`, and `a (n, m) = exp n / b (n, m)`; outside this range `a (n, m) = 0`.
The supremum of `a` is attained at the left end of the range, the variation is twice the supremum,
and the largest value over all `n ≥ 2` is `exp 4 / 5`, attained for `n = 4`.
-/

open Finset

namespace SteinAndFourier

/-- The unnormalised Poisson weight. -/
noncomputable def poissonWeight (n k : ℕ) : ℝ := (n : ℝ) ^ k / (k.factorial : ℝ)

/-- The window sum `b (n, m)`. -/
noncomputable def windowSum (n : ℕ) (m : ℤ) : ℝ :=
  ∑ k ∈ (range m.toNat).filter (fun k : ℕ => (m : ℝ) - √n ≤ (k : ℝ)), poissonWeight n k

/-- The sequence `a (n, m)`, `m ∈ ℤ`. -/
noncomputable def windowRecip (n : ℕ) (m : ℤ) : ℝ :=
  if (n : ℝ) - √n ≤ m ∧ m ≤ n then Real.exp n / windowSum n m else 0

/-- The variation of a sequence indexed by the integers. -/
noncomputable def seqVariation (a : ℤ → ℝ) : ℝ := ∑' m : ℤ, |a (m + 1) - a m|

/-- The window sums in terms of the distance to the left end of the range. -/
noncomputable def shiftedSum (n i : ℕ) : ℝ :=
  ∑ j ∈ range n.sqrt, poissonWeight n (n - 2 * n.sqrt + i + j)

theorem poissonWeight_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < poissonWeight n k := by
  unfold poissonWeight
  positivity

theorem two_sqrt_le {n : ℕ} (hn : 2 ≤ n) : 2 * n.sqrt ≤ n := by
  have h1 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  by_cases h : 2 ≤ n.sqrt
  · nlinarith
  · omega

theorem sqrt_pos_of {n : ℕ} (hn : 2 ≤ n) : 0 < n.sqrt := Nat.sqrt_pos.mpr (by omega)

theorem natCast_le_sqrt_iff (d n : ℕ) : (d : ℝ) ≤ √n ↔ d ≤ n.sqrt := by
  rw [Real.le_sqrt (Nat.cast_nonneg d), Nat.le_sqrt']
  · exact_mod_cast Iff.rfl
  · exact Nat.cast_nonneg n

theorem windowSum_eq {n i : ℕ} (hn : 2 ≤ n) :
    windowSum n ((n - n.sqrt + i : ℕ) : ℤ) = shiftedSum n i := by
  have h2 := two_sqrt_le hn
  set r := n.sqrt with hr
  unfold windowSum shiftedSum
  have hfilter : (range ((n - r + i : ℕ) : ℤ).toNat).filter
      (fun k : ℕ => (((n - r + i : ℕ) : ℤ) : ℝ) - √n ≤ (k : ℝ)) = Ico (n - 2 * r + i) (n - r + i) := by
    ext k
    simp only [Int.toNat_natCast, mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hk, h⟩
      have h3 : (((n - r + i - k : ℕ)) : ℝ) ≤ √n := by
        rw [Nat.cast_sub hk.le]
        push_cast at h ⊢
        linarith
      have := (natCast_le_sqrt_iff _ _).mp h3
      omega
    · rintro ⟨h, hk⟩
      refine ⟨hk, ?_⟩
      have h3 : (n - r + i - k : ℕ) ≤ n.sqrt := by omega
      have h4 := (natCast_le_sqrt_iff _ _).mpr h3
      rw [Nat.cast_sub hk.le] at h4
      push_cast at h4 ⊢
      linarith
  rw [hfilter, sum_Ico_eq_sum_range]
  congr 2
  omega

theorem shiftedSum_pos {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : 0 < shiftedSum n i :=
  sum_pos (fun _ _ => poissonWeight_pos (by omega) _)
    (nonempty_range_iff.mpr (sqrt_pos_of hn).ne')

theorem poissonWeight_succ (n k : ℕ) :
    poissonWeight n (k + 1) * ((k : ℝ) + 1) = poissonWeight n k * n := by
  unfold poissonWeight
  rw [Nat.factorial_succ]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem poissonWeight_le_succ {n k : ℕ} (hn : 0 < n) (hk : k + 1 ≤ n) :
    poissonWeight n k ≤ poissonWeight n (k + 1) := by
  have h1 := poissonWeight_succ n k
  have h2 : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
  have h3 := poissonWeight_pos hn (k + 1)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_of_mul_le_mul_right ?_ hn'
  rw [← h1]
  gcongr

theorem shiftedSum_le_succ {n i : ℕ} (hn : 2 ≤ n) (hi : i < n.sqrt) :
    shiftedSum n i ≤ shiftedSum n (i + 1) := by
  have h2 := two_sqrt_le hn
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have := poissonWeight_le_succ (n := n) (k := n - 2 * n.sqrt + i + j) (by omega) (by omega)
  rwa [show n - 2 * n.sqrt + (i + 1) + j = n - 2 * n.sqrt + i + j + 1 by omega]

theorem windowRecip_eq {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n.sqrt) :
    windowRecip n ((n - n.sqrt + i : ℕ) : ℤ) = Real.exp n / shiftedSum n i := by
  have h2 := two_sqrt_le hn
  have h1 : (n : ℝ) - √n ≤ (((n - n.sqrt + i : ℕ) : ℤ) : ℝ) := by
    have := Real.nat_sqrt_le_real_sqrt (a := n)
    push_cast [Nat.cast_sub (show n.sqrt ≤ n by omega)]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h3 : ((n - n.sqrt + i : ℕ) : ℤ) ≤ n := by omega
  rw [windowRecip, ite_eq_left ⟨h1, h3⟩, windowSum_eq hn]

theorem windowRecip_eq_zero {n : ℕ} {m : ℤ} (h : m < (n : ℤ) - n.sqrt ∨ (n : ℤ) < m) :
    windowRecip n m = 0 := by
  rw [windowRecip, ite_eq_right]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (n : ℤ) - m = d := ⟨((n : ℤ) - m).toNat, by omega⟩
    have h3 : (d : ℝ) ≤ √n := by
      have : ((n : ℝ)) - m = d := by exact_mod_cast hd
      linarith
    have := (natCast_le_sqrt_iff _ _).mp h3
    omega
  · omega

theorem recip_antitone {n i : ℕ} (hn : 2 ≤ n) (hi : i < n.sqrt) :
    Real.exp n / shiftedSum n (i + 1) ≤ Real.exp n / shiftedSum n i := by
  have := shiftedSum_pos hn i
  gcongr
  exact shiftedSum_le_succ hn hi

/-- The variation of the sequence `a (n, ·)` is twice its value at the left end of the range. -/
theorem seqVariation_windowRecip {n : ℕ} (hn : 2 ≤ n) :
    seqVariation (windowRecip n) = 2 * (Real.exp n / shiftedSum n 0) := by
  have h2 := two_sqrt_le hn
  set r := n.sqrt with hr
  let φ : ℕ → ℤ := fun i => (n : ℤ) - r - 1 + i
  have hφ : Set.InjOn φ (range (r + 2) : Finset ℕ) := fun a _ b _ h => by
    simp only [φ] at h; omega
  have hzero : ∀ m ∉ (range (r + 2)).image φ, |windowRecip n (m + 1) - windowRecip n m| = 0 := by
    intro m hm
    have hm' : m < (n : ℤ) - r - 1 ∨ (n : ℤ) < m := by
      by_contra hc
      push Not at hc
      refine hm (mem_image.mpr ⟨(m - ((n : ℤ) - r - 1)).toNat, ?_, ?_⟩)
      · rw [mem_range]; omega
      · simp only [φ]; omega
    rw [windowRecip_eq_zero (m := m) (by omega), windowRecip_eq_zero (m := m + 1) (by omega)]
    simp
  rw [seqVariation, tsum_eq_sum hzero, sum_image hφ]
  have g0 : windowRecip n (φ 0) = 0 := windowRecip_eq_zero (by simp only [φ]; omega)
  have g1 : ∀ i ≤ r, windowRecip n (φ (i + 1)) = Real.exp n / shiftedSum n i := by
    intro i hi
    rw [← windowRecip_eq hn hi]
    congr 1
    simp only [φ]
    omega
  have g2 : windowRecip n (φ (r + 1) + 1) = 0 :=
    windowRecip_eq_zero (by simp only [φ]; push_cast; omega)
  have hsucc : ∀ i, φ i + 1 = φ (i + 1) := fun i => by simp only [φ]; push_cast; ring
  rw [sum_range_succ, sum_range_succ', g2, g1 r le_rfl]
  simp only [hsucc, g0, sub_zero]
  rw [g1 0 (Nat.zero_le _)]
  have hpos : ∀ i, 0 < Real.exp n / shiftedSum n i := fun i =>
    div_pos (Real.exp_pos _) (shiftedSum_pos hn i)
  have h3 : ∀ i ∈ range r, |windowRecip n (φ (i + 1 + 1)) - windowRecip n (φ (i + 1))| =
      Real.exp n / shiftedSum n i - Real.exp n / shiftedSum n (i + 1) := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [g1 (i + 1) (by omega), g1 i (by omega), abs_sub_comm, abs_of_nonneg]
    linarith [recip_antitone hn hi']
  rw [sum_congr rfl h3, sum_range_sub', abs_of_pos (hpos 0), zero_sub, abs_neg, abs_of_pos (hpos r)]
  ring

/-- The sequence is dominated by its value at the left end of the range. -/
theorem windowRecip_le {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    0 ≤ windowRecip n m ∧ windowRecip n m ≤ Real.exp n / shiftedSum n 0 := by
  have hpos : ∀ i, 0 < Real.exp n / shiftedSum n i := fun i =>
    div_pos (Real.exp_pos _) (shiftedSum_pos hn i)
  by_cases h : m < (n : ℤ) - n.sqrt ∨ (n : ℤ) < m
  · rw [windowRecip_eq_zero h]
    exact ⟨le_rfl, (hpos 0).le⟩
  · push Not at h
    have h2 := two_sqrt_le hn
    obtain ⟨i, hi⟩ : ∃ i : ℕ, m = ((n - n.sqrt + i : ℕ) : ℤ) :=
      ⟨(m - ((n : ℤ) - n.sqrt)).toNat, by omega⟩
    have hi' : i ≤ n.sqrt := by omega
    rw [hi, windowRecip_eq hn hi']
    refine ⟨(hpos i).le, ?_⟩
    clear hi h
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (recip_antitone hn (by omega)).trans (ih (by omega))

/-- The finite verification behind `five_mul_exp_le_small`. -/
theorem integer_check : ∀ n < 100, 5 ≤ n → ∀ r < 10, r * r ≤ n → n < (r + 1) * (r + 1) →
    5 * 27182818286 ^ (n - 4) * n.factorial ≤
      10000000000 ^ (n - 4) * ∑ j ∈ range r,
        n ^ (n - 2 * r + j) * (n.factorial / (n - 2 * r + j).factorial) := by
  decide +kernel

theorem shiftedSum_four : shiftedSum 4 0 = 5 := by
  have : Nat.sqrt 4 = 2 := by norm_num
  simp [shiftedSum, this, sum_range_succ, poissonWeight]
  norm_num

theorem five_mul_exp_le_small {n : ℕ} (hn : 2 ≤ n) (h : n < 100) :
    5 * Real.exp n ≤ Real.exp 4 * shiftedSum n 0 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  by_cases h5 : 5 ≤ n
  · have hs1 := Nat.sqrt_le n
    have hs2 := Nat.sqrt_lt_self (by omega : 1 < n)
    have hs3 := Nat.lt_succ_sqrt n
    have h10 : n.sqrt < 10 := Nat.sqrt_lt.mpr (by omega)
    have key := integer_check n h h5 n.sqrt h10 hs1 hs3
    have h2 := two_sqrt_le hn
    have keyR : (5 : ℝ) * 27182818286 ^ (n - 4) * n.factorial ≤
        10000000000 ^ (n - 4) * (shiftedSum n 0 * n.factorial) := by
      have hsum : ((∑ j ∈ range n.sqrt, n ^ (n - 2 * n.sqrt + j) *
          (n.factorial / (n - 2 * n.sqrt + j).factorial) : ℕ) : ℝ) = shiftedSum n 0 * n.factorial := by
        rw [shiftedSum, sum_mul, Nat.cast_sum]
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        have hd : (n - 2 * n.sqrt + j).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (by omega)
        rw [Nat.cast_mul, Nat.cast_div hd (by positivity), poissonWeight]
        push_cast
        simp only [add_zero]
        ring
      rw [← hsum]
      exact_mod_cast key
    have hf : (0 : ℝ) < n.factorial := by positivity
    have h3 : (5 : ℝ) * 27182818286 ^ (n - 4) ≤ 10000000000 ^ (n - 4) * shiftedSum n 0 := by
      refine le_of_mul_le_mul_right ?_ hf
      linarith
    have h4 : Real.exp n = Real.exp 4 * Real.exp 1 ^ (n - 4) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast [Nat.cast_sub (show 4 ≤ n by omega)]
      ring
    have h5 : Real.exp 1 ^ (n - 4) ≤ (27182818286 / 10000000000) ^ (n - 4) := by
      gcongr
      linarith [Real.exp_one_lt_d9]
    have h6 : 5 * (27182818286 / 10000000000 : ℝ) ^ (n - 4) ≤ shiftedSum n 0 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    rw [h4]
    have h7 := Real.exp_pos 4
    calc 5 * (Real.exp 4 * Real.exp 1 ^ (n - 4)) = Real.exp 4 * (5 * Real.exp 1 ^ (n - 4)) := by ring
      _ ≤ _ := by gcongr; linarith
  · have e2 : (5 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    interval_cases n
    · have h0 : Nat.sqrt 2 = 1 := by norm_num
      have h1 : shiftedSum 2 0 = 1 := by simp [shiftedSum, h0, poissonWeight]
      have h2 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [h1, h2]
      push_cast
      nlinarith [Real.exp_pos 2]
    · have h0 : Nat.sqrt 3 = 1 := by norm_num
      have h1 : shiftedSum 3 0 = 3 := by simp [shiftedSum, h0, poissonWeight]
      have h2 : Real.exp 4 = Real.exp 3 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h1, h2]
      push_cast
      nlinarith [Real.exp_pos 3]
    · rw [shiftedSum_four]
      push_cast
      linarith

/-- The exponent in the lower bound for the weights below the mean. -/
noncomputable def expo (n i : ℕ) : ℝ :=
  (i : ℝ) * (i - 1) / (2 * n) + 5 / 4 * ((i - 1) * i * (2 * i - 1)) / (6 * n ^ 2)

theorem expo_succ {n : ℕ} (hn : 0 < n) (i : ℕ) :
    expo n (i + 1) = expo n i + ((i : ℝ) / n + 5 / 4 * ((i : ℝ) / n) ^ 2) := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold expo
  push_cast
  field_simp
  ring

theorem sum_expo {n : ℕ} (hn : 0 < n) (a m : ℕ) :
    ∑ j ∈ range m, expo n (a + 1 + j) =
      (((a + m : ℝ) ^ 3 - (a + m)) / (6 * n) + 5 / 4 * ((a + m) ^ 2 * ((a + m) ^ 2 - 1)) / (12 * n ^ 2)) -
      (((a : ℝ) ^ 3 - a) / (6 * n) + 5 / 4 * (a ^ 2 * ((a : ℝ) ^ 2 - 1)) / (12 * n ^ 2)) := by
  have : (n : ℝ) ≠ 0 := by positivity
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, ih, expo]
      push_cast
      field_simp
      ring

theorem exp_le_one_sub {x : ℝ} (h : x ≤ 1 / 5) :
    Real.exp (-(x + 5 / 4 * x ^ 2)) ≤ 1 - x := by
  have h1 : 0 < 1 - x := by linarith
  rw [← Real.le_log_iff_exp_le h1]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
  have h2 : (1 - x)⁻¹ ≤ 1 + x + 5 / 4 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 / 5 - x)]
  linarith

theorem poissonWeight_lower {n r : ℕ} (hr : 10 ≤ r) (h : r * r ≤ n) (i : ℕ) (hi : i ≤ 2 * r) :
    poissonWeight n n * Real.exp (-expo n i) ≤ poissonWeight n (n - i) := by
  have hn : 0 < n := by nlinarith
  have hrn : 10 * r ≤ n := by nlinarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  induction i with
  | zero => simp [expo]
  | succ i ih =>
      have ih := ih (by omega)
      have h1 := poissonWeight_succ n (n - (i + 1))
      rw [show n - (i + 1) + 1 = n - i by omega] at h1
      have h2 : ((n - (i + 1) : ℕ) : ℝ) + 1 = n - i := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h2] at h1
      have hx : (i : ℝ) / n ≤ 1 / 5 := by
        rw [div_le_iff₀ hnR]
        have : ((5 * i : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 5 * i ≤ n)
        push_cast at this
        linarith
      have h3 : poissonWeight n (n - (i + 1)) = poissonWeight n (n - i) * (1 - (i : ℝ) / n) := by
        field_simp
        linarith
      rw [h3, expo_succ hn, neg_add, Real.exp_add, ← mul_assoc]
      have h4 := exp_le_one_sub (x := (i : ℝ) / n) hx
      have h5 := (poissonWeight_pos hn (n - i)).le
      gcongr

/-- The explicit upper Stirling bound. -/
theorem poissonWeight_self_lower {n : ℕ} (hn : 0 < n) :
    Real.exp n / (Real.exp 1 * √n) ≤ poissonWeight n n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Stirling.stirlingSeq n ≤ Real.exp 1 / √2 := by
    rw [← Stirling.stirlingSeq_one]
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
    simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at this
    rwa [show n - 1 + 1 = n by omega] at this
  have h2 : (n.factorial : ℝ) ≤ Real.exp 1 * √n * (n / Real.exp 1) ^ n := by
    rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num)]
    field_simp
  rw [poissonWeight, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.exp n * n.factorial ≤ Real.exp n * (Real.exp 1 * √n * (n / Real.exp 1) ^ n) := by gcongr
    _ = _ := by
        have h3 : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
        rw [div_pow, h3]
        field_simp

theorem five_mul_exp_le_large {n : ℕ} (h : 100 ≤ n) :
    5 * Real.exp n ≤ Real.exp 4 * shiftedSum n 0 := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set r := n.sqrt with hr
  have hr10 : 10 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hrn : r * r ≤ n := Nat.sqrt_le n
  have hrn' : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
  have h2 := two_sqrt_le (n := n) (by omega)
  have hr10R : (10 : ℝ) ≤ r := by exact_mod_cast hr10
  -- the ratio `s = r / √n`
  have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt hnR.le
  have hsq0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  set s : ℝ := r / √n with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = r ^ 2 / n := by rw [hs, div_pow, Real.sq_sqrt hnR.le]
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hsq0]
    exact Real.nat_sqrt_le_real_sqrt
  have hs9 : 10 / 11 ≤ s := by
    rw [hs, le_div_iff₀ hsq0]
    have h3 : √(n : ℝ) ≤ r + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (n : ℝ) ≤ ((r + 1) * (r + 1) : ℕ) := by exact_mod_cast hrn'.le
      push_cast at this
      nlinarith
    linarith
  -- reordering of the window
  have hW : shiftedSum n 0 = ∑ j ∈ range r, poissonWeight n (n - (r + 1 + j)) := by
    rw [shiftedSum, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    congr 1
    omega
  have hterm : ∀ j ∈ range r, poissonWeight n n * (Real.exp (-(27 / 20)) *
      (1 + 27 / 20 - expo n (r + 1 + j))) ≤ poissonWeight n (n - (r + 1 + j)) := by
    intro j hj
    have hj' := mem_range.mp hj
    refine le_trans ?_ (poissonWeight_lower hr10 hrn (r + 1 + j) (by omega))
    have h5 := (poissonWeight_pos hn n).le
    gcongr
    have h6 := Real.add_one_le_exp (27 / 20 - expo n (r + 1 + j))
    calc Real.exp (-(27 / 20)) * (1 + 27 / 20 - expo n (r + 1 + j))
        ≤ Real.exp (-(27 / 20)) * Real.exp (27 / 20 - expo n (r + 1 + j)) := by
          gcongr; linarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hE : ∑ j ∈ range r, expo n (r + 1 + j) ≤ 27 / 20 * r * s ^ 2 := by
    rw [sum_expo hn, hs2]
    have h7 : (r : ℝ) ^ 2 ≤ n := by
      have : ((r * r : ℕ) : ℝ) ≤ n := by exact_mod_cast hrn
      push_cast at this; nlinarith
    have h8 : ((r + r : ℝ) ^ 3 - (r + r)) / (6 * n) + 5 / 4 * ((r + r) ^ 2 * ((r + r) ^ 2 - 1)) / (12 * n ^ 2)
        - (((r : ℝ) ^ 3 - r) / (6 * n) + 5 / 4 * (r ^ 2 * ((r : ℝ) ^ 2 - 1)) / (12 * n ^ 2)) =
        (7 * (r : ℝ) ^ 3 - r) / (6 * n) + (25 / 16 * (r : ℝ) ^ 4 - 5 / 16 * r ^ 2) / n ^ 2 := by
      field_simp
      ring
    rw [h8]
    have h9 : (7 * (r : ℝ) ^ 3 - r) / (6 * n) ≤ 7 / 6 * (r ^ 3 / n) := by
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    have h10 : (25 / 16 * (r : ℝ) ^ 4 - 5 / 16 * r ^ 2) / n ^ 2 ≤ 5 / 32 * (r ^ 3 / n) := by
      have h11 : (25 / 16 * (r : ℝ) ^ 4 - 5 / 16 * r ^ 2) / n ^ 2 ≤ 25 / 16 * (r ^ 2 / n) := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg (r : ℝ))]
      refine h11.trans ?_
      have h12 : 10 * ((r : ℝ) ^ 2 / n) ≤ r ^ 3 / n := by
        rw [← mul_div_assoc]
        gcongr
        nlinarith [sq_nonneg (r : ℝ)]
      linarith
    have h13 : 27 / 20 * (r : ℝ) * (r ^ 2 / n) = 27 / 20 * (r ^ 3 / n) := by ring
    rw [h13]
    have h14 : 0 ≤ (r : ℝ) ^ 3 / n := by positivity
    linarith
  have hsum := sum_le_sum hterm
  rw [← hW, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have h15 : √(n : ℝ) ≤ r * (1 + 27 / 20) - ∑ j ∈ range r, expo n (r + 1 + j) := by
    have h16 : (r : ℝ) = s * √n := by rw [hs]; field_simp
    have h17 : 1 ≤ s * (1 + 27 / 20 * (1 - s ^ 2)) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)
        (by nlinarith : (0 : ℝ) ≤ 27 / 20 * s * (1 + s) - 1)]
    calc √(n : ℝ) ≤ (s * (1 + 27 / 20 * (1 - s ^ 2))) * √n := by nlinarith
      _ = r * (1 + 27 / 20) - 27 / 20 * r * s ^ 2 := by rw [h16]; ring
      _ ≤ _ := by linarith
  have h18 := poissonWeight_self_lower hn
  have h22 := (poissonWeight_pos hn n).le
  have h19 : 5 ≤ Real.exp (33 / 20) := by
    have h20 := Real.quadratic_le_exp_of_nonneg (x := 13 / 20) (by norm_num)
    have h21 : Real.exp (33 / 20) = Real.exp 1 * Real.exp (13 / 20) := by
      rw [← Real.exp_add]; norm_num
    rw [h21]
    nlinarith [Real.exp_one_gt_d9]
  calc 5 * Real.exp n ≤ Real.exp (33 / 20) * Real.exp n := by gcongr
    _ = Real.exp 4 * (Real.exp n / (Real.exp 1 * √n) * (Real.exp (-(27 / 20)) * √n)) := by
        have : Real.exp 4 = Real.exp (33 / 20) * Real.exp 1 * Real.exp (27 / 20) := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        rw [this, Real.exp_neg]
        field_simp
    _ ≤ Real.exp 4 * (poissonWeight n n * (Real.exp (-(27 / 20)) *
          (r * (1 + 27 / 20) - ∑ j ∈ range r, expo n (r + 1 + j)))) := by gcongr
    _ ≤ _ := by gcongr

theorem five_mul_exp_le {n : ℕ} (hn : 2 ≤ n) : 5 * Real.exp n ≤ Real.exp 4 * shiftedSum n 0 := by
  rcases lt_or_ge n 100 with h | h
  · exact five_mul_exp_le_small hn h
  · exact five_mul_exp_le_large h

/-- **Sharp bounds for the reciprocal Poisson windows**, valid for all `n ≥ 2`. -/
theorem windowRecip_bounds {n : ℕ} (hn : 2 ≤ n) :
    (∀ m, |windowRecip n m| ≤ Real.exp 4 / 5) ∧
      seqVariation (windowRecip n) ≤ 2 * Real.exp 4 / 5 := by
  have h1 : Real.exp n / shiftedSum n 0 ≤ Real.exp 4 / 5 := by
    rw [div_le_div_iff₀ (shiftedSum_pos hn 0) (by norm_num)]
    linarith [five_mul_exp_le hn]
  refine ⟨fun m => ?_, ?_⟩
  · obtain ⟨h2, h3⟩ := windowRecip_le hn m
    rw [abs_of_nonneg h2]
    exact h3.trans h1
  · rw [seqVariation_windowRecip hn]
    linarith

/-- For `n = 4` both bounds are attained. -/
theorem windowRecip_attained :
    windowRecip 4 2 = Real.exp 4 / 5 ∧ seqVariation (windowRecip 4) = 2 * Real.exp 4 / 5 := by
  have h0 : Nat.sqrt 4 = 2 := by norm_num
  constructor
  · have := windowRecip_eq (n := 4) (i := 0) (by norm_num) (Nat.zero_le _)
    rw [shiftedSum_four, h0] at this
    simpa using this
  · rw [seqVariation_windowRecip (by norm_num), shiftedSum_four]
    push_cast
    ring

/-- A numerical form of the bound on the variation. -/
theorem seqVariation_lt {n : ℕ} (hn : 2 ≤ n) : seqVariation (windowRecip n) < 22 := by
  refine (windowRecip_bounds hn).2.trans_lt ?_
  have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr; exact Real.exp_one_lt_d9
  rw [h1]
  norm_num at h2 ⊢
  linarith

end SteinAndFourier
