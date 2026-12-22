import SteinAndFourier.Burkholder

/-!
# Stein inequalities from randomised martingale inequalities

`UpperRandomised p X K` is the upper randomised martingale inequality in `L^p(X)`. It is shown to imply
the Stein inequality in `L^p(X)` with the same constant (Bourgain), and, when it is assumed for the dual
space with the conjugate exponent, the Stein inequality in `L^p(X)` with the same constant
(cf. Eskenazis). Both hold for all filtrations on all probability spaces.
-/

open Finset MeasureTheory

namespace SteinAndFourier

/-! ### More on averages over signs -/

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : Type*} [AddCommGroup X] [Module ℝ X]

theorem signAvg_comm (F : (ι → Bool) → (κ → Bool) → ℝ) :
    signAvg (fun s => signAvg (F s)) = signAvg fun t => signAvg fun s => F s t := by
  simp only [signAvg, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [div_right_comm]

theorem signMean_const (x : X) : signMean (fun _ : ι → Bool => x) = x := by
  simp only [signMean, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp

theorem signMean_sum {α : Type*} (A : Finset α) (F : α → (ι → Bool) → X) :
    signMean (fun s => ∑ a ∈ A, F a s) = ∑ a ∈ A, signMean (F a) := by
  simp only [signMean, sum_comm (s := (univ : Finset (ι → Bool))), smul_sum]

theorem signMean_smul (c : ℝ) (F : (ι → Bool) → X) :
    signMean (fun s => c • F s) = c • signMean F := by
  simp only [signMean, ← smul_sum]
  rw [smul_comm]

theorem signMean_neg (F : (ι → Bool) → X) : signMean (fun s => -F s) = -signMean F := by
  simp [signMean]

theorem eq_zero_of_eq_neg {y : X} (h : y = -y) : y = 0 := by
  have h4 : (2 : ℝ) • y = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel y
  calc y = (2 : ℝ)⁻¹ • ((2 : ℝ) • y) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h4, smul_zero]

/-- A function that does not depend on the `j`-th sign is orthogonal to it. -/
theorem signMean_sgn_smul_eq_zero (j : ι) (F : (ι → Bool) → X)
    (h : ∀ s t : ι → Bool, (∀ i, i ≠ j → s i = t i) → F s = F t) :
    signMean (fun s => sgn (s j) • F s) = 0 := by
  have h1 := signMean_twist (fun k => decide (k ≠ j)) (fun s : ι → Bool => sgn (s j) • F s)
  have h2 : (fun s : ι → Bool => sgn (s j == decide (j ≠ j)) • F (fun i => s i == decide (i ≠ j))) =
      fun s => -(sgn (s j) • F s) := by
    funext s
    rw [h (fun i => s i == decide (i ≠ j)) s fun i hi => by simp [hi], sgn_beq]
    simp
  rw [h2, signMean_neg] at h1
  exact eq_zero_of_eq_neg h1.symm

theorem signMean_sgn (j : ι) (x : X) : signMean (fun s : ι → Bool => sgn (s j) • x) = 0 :=
  signMean_sgn_smul_eq_zero j (fun _ => x) fun _ _ _ => rfl

end

/-! ### Probability on the product of the signs and the given space -/

section product
variable {m : ℕ}

/-- The uniform probability on the signs. -/
noncomputable def signMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  ((2 : ENNReal) ^ m)⁻¹ • Measure.count

theorem count_signs (m : ℕ) : (Measure.count : Measure (Fin m → Bool)) Set.univ = 2 ^ m := by
  rw [Measure.count_univ]
  simp [ENat.card_eq_coe_fintype_card]

instance (m : ℕ) : IsProbabilityMeasure (signMeasure m) := by
  constructor
  rw [signMeasure, _root_.smul_apply, count_signs, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem ae_signMeasure {P : (Fin m → Bool) → Prop} (h : ∀ᵐ s ∂signMeasure m, P s) (s : Fin m → Bool) :
    P s := by
  rw [signMeasure, Measure.ae_ennreal_smul_measure_iff (by simp), ae_iff, Measure.count_eq_zero_iff] at h
  by_contra hs
  have : s ∈ {a | ¬P a} := hs
  rw [h] at this
  exact this

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem integral_signMeasure [CompleteSpace X] (F : (Fin m → Bool) → X) : ∫ s, F s ∂signMeasure m = signMean F := by
  rw [signMeasure, integral_smul_measure, integral_count, signMean]
  simp

theorem signMean_real (F : (Fin m → Bool) → ℝ) : signMean F = signAvg F := by
  simp [signMean, signAvg, div_eq_inv_mul]

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_signMean {F : (Fin m → Bool) → Ω → X} (hF : ∀ s, Integrable (F s) μ) :
    ∫ ω, signMean (fun s => F s ω) ∂μ = signMean fun s => ∫ ω, F s ω ∂μ := by
  simp only [signMean]
  rw [integral_smul, integral_finsetSum _ fun s _ => hF s]

theorem integral_signAvg {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (ι → Bool) → Ω → ℝ}
    (hF : ∀ s, Integrable (F s) μ) :
    ∫ ω, signAvg (fun s => F s ω) ∂μ = signAvg fun s => ∫ ω, F s ω ∂μ := by
  simp only [signAvg]
  rw [integral_div, integral_finsetSum _ fun s _ => hF s]

theorem integrable_signAvg {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (ι → Bool) → Ω → ℝ}
    (hF : ∀ s, Integrable (F s) μ) : Integrable (fun ω => signAvg fun s => F s ω) μ := by
  simp only [signAvg]
  exact (integrable_finsetSum _ fun s _ => hF s).div_const _

/-- Sections of an integrable function on the product. -/
theorem integrable_section {G : (Fin m → Bool) × Ω → X} (hG : Integrable G ((signMeasure m).prod μ))
    (s : Fin m → Bool) : Integrable (fun ω => G (s, ω)) μ :=
  ae_signMeasure hG.prod_right_ae s

theorem ae_section {P : (Fin m → Bool) × Ω → Prop} (h : ∀ᵐ z ∂(signMeasure m).prod μ, P z) :
    ∀ᵐ ω ∂μ, ∀ s, P (s, ω) := by
  rw [ae_all_iff]
  exact ae_signMeasure (Measure.ae_ae_of_ae_prod h)

theorem setIntegral_univ_prod [CompleteSpace X] {G : (Fin m → Bool) × Ω → X}
    (hG : Integrable G ((signMeasure m).prod μ)) (A : Set Ω) :
    ∫ z in Set.univ ×ˢ A, G z ∂(signMeasure m).prod μ = ∫ ω in A, signMean (fun s => G (s, ω)) ∂μ := by
  rw [setIntegral_prod _ hG.integrableOn, setIntegral_univ, integral_signMeasure]
  simp only [signMean]
  rw [integral_smul, integral_finsetSum _ fun s _ => (integrable_section hG s).integrableOn]

theorem integral_product [CompleteSpace X] {G : (Fin m → Bool) × Ω → X} (hG : Integrable G ((signMeasure m).prod μ)) :
    ∫ z, G z ∂(signMeasure m).prod μ = signMean fun s => ∫ ω, G (s, ω) ∂μ := by
  rw [integral_prod _ hG, integral_signMeasure]

/-- A function on the product is in `L^p` when its sections are. -/
theorem memLp_product {p : ENNReal} {G : (Fin m → Bool) → Ω → X} (hG : ∀ s, MemLp (G s) p μ) :
    MemLp (fun z : (Fin m → Bool) × Ω => G z.1 z.2) p ((signMeasure m).prod μ) := by
  have h1 : (fun z : (Fin m → Bool) × Ω => G z.1 z.2) = fun z => ∑ s : Fin m → Bool,
      (({s} : Set (Fin m → Bool)) ×ˢ (Set.univ : Set Ω)).indicator (fun z => G s z.2) z := by
    funext z
    rw [sum_eq_single z.1]
    · simp [Set.indicator]
    · intro s _ hs
      rw [Set.indicator_of_notMem]
      simpa using fun h => hs h.symm
    · simp
  rw [h1]
  refine memLp_finsetSum _ fun s _ => MemLp.indicator ?_ ?_
  · exact ((measurableSet_singleton s).prod MeasurableSet.univ).nullMeasurableSet
  · exact (hG s).comp_measurePreserving measurePreserving_snd

theorem memLp_section {p : ENNReal} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {G : (Fin m → Bool) × Ω → X}
    (hG : MemLp G p ((signMeasure m).prod μ)) (s : Fin m → Bool) : MemLp (fun ω => G (s, ω)) p μ := by
  have h1 : AEStronglyMeasurable (fun ω => G (s, ω)) μ := by
    have := hG.aestronglyMeasurable.prodMk_left
    exact ae_signMeasure this s
  rw [← integrable_norm_rpow_iff h1 hp0 hp]
  exact integrable_section (hG.integrable_norm_rpow hp0 hp) s

/-! ### The filtration -/

/-- Replace all signs with index at least `r` by a fixed value. -/
def truncSigns (r : ℕ) (s : Fin m → Bool) : Fin m → Bool := fun i => if i.val < r then s i else false

/-- The map that forgets the signs with index at least `r`. -/
def truncMap (Ω : Type*) (r : ℕ) (z : (Fin m → Bool) × Ω) : (Fin m → Bool) × Ω := (truncSigns r z.1, z.2)

/-- The `σ`-algebra generated by the first `r` signs and by `ℱ`. -/
def tailSigma (m r : ℕ) (ℱ : MeasurableSpace Ω) : MeasurableSpace ((Fin m → Bool) × Ω) :=
  MeasurableSpace.comap (truncMap Ω r) (MeasurableSpace.pi.prod ℱ)

theorem measurable_truncMap (r : ℕ) {ℱ ℱ' : MeasurableSpace Ω} (h : ℱ ≤ ℱ') :
    @Measurable _ _ (MeasurableSpace.pi.prod ℱ') (MeasurableSpace.pi.prod ℱ)
      (truncMap (m := m) Ω r) := by
  have h1 : @Measurable _ _ (MeasurableSpace.pi.prod ℱ') (MeasurableSpace.pi.prod ℱ')
      (truncMap (m := m) Ω r) := by
    letI := ℱ'
    exact ((measurable_of_finite (truncSigns (m := m) r)).comp measurable_fst).prodMk measurable_snd
  exact h1.mono le_rfl (sup_le_sup le_rfl (MeasurableSpace.comap_mono h))

theorem truncMap_truncMap {r r' : ℕ} (h : r ≤ r') (z : (Fin m → Bool) × Ω) :
    truncMap Ω r (truncMap Ω r' z) = truncMap Ω r z := by
  simp only [truncMap, Prod.mk.injEq, and_true]
  funext i
  by_cases hi : i.val < r
  · simp [truncSigns, hi, hi.trans_le h]
  · simp [truncSigns, hi]

theorem tailSigma_mono {r r' : ℕ} (h : r ≤ r') {ℱ ℱ' : MeasurableSpace Ω} (hℱ : ℱ ≤ ℱ') :
    tailSigma m r ℱ ≤ tailSigma m r' ℱ' := by
  rintro B ⟨B', hB', rfl⟩
  refine ⟨truncMap Ω r ⁻¹' B', measurable_truncMap r hℱ hB', ?_⟩
  ext z
  simp only [Set.mem_preimage, truncMap_truncMap h]

theorem tailSigma_le (r : ℕ) {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ m₀) :
    tailSigma m r ℱ ≤ (MeasurableSpace.pi.prod m₀ : MeasurableSpace ((Fin m → Bool) × Ω)) := by
  rintro B ⟨B', hB', rfl⟩
  exact measurable_truncMap r hℱ hB'

theorem tailSigma_full : tailSigma m m m₀ = MeasurableSpace.pi.prod m₀ := by
  have : truncMap Ω m = (id : (Fin m → Bool) × Ω → _) := by
    funext z
    refine Prod.ext (funext fun i => ?_) rfl
    simp [truncMap, truncSigns]
  rw [tailSigma, this, MeasurableSpace.comap_id]

theorem stronglyMeasurable_section {r : ℕ} {ℱ : MeasurableSpace Ω} {h : (Fin m → Bool) × Ω → X}
    (hh : StronglyMeasurable[tailSigma m r ℱ] h) (s : Fin m → Bool) :
    StronglyMeasurable[ℱ] fun ω => h (s, ω) := by
  have hm : @Measurable Ω ((Fin m → Bool) × Ω) ℱ (tailSigma m r ℱ) (fun ω => (s, ω)) := by
    rintro _ ⟨B', hB', rfl⟩
    letI := ℱ
    exact (measurable_prodMk_left (x := truncSigns r s)) hB'
  exact hh.comp_measurable hm

theorem eq_of_truncSigns_eq {r : ℕ} {ℱ : MeasurableSpace Ω} {h : (Fin m → Bool) × Ω → X}
    (hh : StronglyMeasurable[tailSigma m r ℱ] h) {s t : Fin m → Bool}
    (hst : truncSigns r s = truncSigns r t) (ω : Ω) : h (s, ω) = h (t, ω) := by
  borelize X
  have h1 : MeasurableSet[tailSigma m r ℱ] (h ⁻¹' {h (t, ω)}) :=
    hh.measurable (measurableSet_singleton _)
  obtain ⟨B', -, hB'⟩ := h1
  have h2 : (t, ω) ∈ h ⁻¹' {h (t, ω)} := rfl
  have h3 : (s, ω) ∈ h ⁻¹' {h (t, ω)} := by
    rw [← hB'] at h2 ⊢
    simp only [Set.mem_preimage, truncMap] at h2 ⊢
    rwa [hst]
  exact h3

theorem stronglyMeasurable_sign {r : ℕ} (ℱ : MeasurableSpace Ω) (j : Fin m) (hj : j.val < r) :
    StronglyMeasurable[tailSigma m r ℱ] fun z : (Fin m → Bool) × Ω => sgn (z.1 j) := by
  have h1 : @Measurable _ _ (MeasurableSpace.pi.prod ℱ) _ fun z : (Fin m → Bool) × Ω => sgn (z.1 j) := by
    letI := ℱ
    exact (measurable_of_finite fun s : Fin m → Bool => sgn (s j)).comp measurable_fst
  have h2 : @Measurable _ _ (tailSigma m r ℱ) _ fun z : (Fin m → Bool) × Ω => sgn (z.1 j) := by
    intro B hB
    refine ⟨_, h1 hB, ?_⟩
    ext z
    simp [truncMap, truncSigns, hj]
  exact h2.stronglyMeasurable

theorem univ_prod_mem (r : ℕ) {ℱ : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet[ℱ] A) :
    MeasurableSet[tailSigma m r ℱ] ((Set.univ : Set (Fin m → Bool)) ×ˢ A) := by
  refine ⟨Set.univ ×ˢ A, ?_, ?_⟩
  · letI := ℱ
    exact MeasurableSet.univ.prod hA
  · ext z
    simp [truncMap]

end product

section product_condExp
variable {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Ω : Type*} {ℱ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Averaging against a sign that is known commutes with the conditional expectation. -/
theorem signMean_condExp_tailSigma {r : ℕ} (hℱ : ℱ ≤ m₀)
    {G : (Fin m → Bool) × Ω → X} (hG : Integrable G ((signMeasure m).prod μ)) (j : Fin m) (hj : j.val < r) :
    (fun ω => signMean fun s => sgn (s j) • ((signMeasure m).prod μ)[G | tailSigma m r ℱ] (s, ω)) =ᵐ[μ]
      μ[fun ω => signMean fun s => sgn (s j) • G (s, ω) | ℱ] := by
  set P := (signMeasure m).prod μ with hP
  have hle := tailSigma_le (m := m) r hℱ
  set H := P[G | tailSigma m r ℱ] with hH
  have hHi : Integrable H P := integrable_condExp
  have hsm := (stronglyMeasurable_sign ℱ j hj).mono hle
  have hbd : ∀ᵐ z ∂P, ‖sgn ((z : (Fin m → Bool) × Ω).1 j)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_sgn]
  have hi1 : ∀ {L : (Fin m → Bool) × Ω → X}, Integrable L P →
      Integrable (fun z => sgn (z.1 j) • L z) P := fun hL =>
    hL.bdd_smul 1 hsm.aestronglyMeasurable hbd
  have hint : ∀ {L : (Fin m → Bool) × Ω → X}, Integrable L P →
      Integrable (fun ω => signMean fun s => sgn (s j) • L (s, ω)) μ := fun hL => by
    simp only [signMean]
    exact (integrable_finsetSum _ fun s _ => (integrable_section hL s).smul (sgn (s j))).smul _
  refine ae_eq_condExp_of_forall_setIntegral_eq hℱ (hint hG)
    (fun A _ _ => (hint hHi).integrableOn) (fun A hA _ => ?_) ?_
  · rw [← setIntegral_univ_prod (hi1 hHi) A, ← setIntegral_univ_prod (hi1 hG) A]
    have h1 := condExp_smul_of_aestronglyMeasurable_left (μ := P)
      (stronglyMeasurable_sign ℱ j hj).aestronglyMeasurable (hi1 hG) hG
    have h2 := setIntegral_condExp hle (hi1 hG) (univ_prod_mem (m := m) r hA)
    rw [← hP, ← h2]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h1] with z hz
    exact hz.symm
  · refine StronglyMeasurable.aestronglyMeasurable ?_
    simp only [signMean]
    refine StronglyMeasurable.const_smul ?_ _
    refine Finset.stronglyMeasurable_fun_sum _ fun s _ => StronglyMeasurable.const_smul ?_ _
    exact stronglyMeasurable_section stronglyMeasurable_condExp s

/-- A function of mean zero in the signs has conditional expectation zero when no sign is known. -/
theorem condExp_tailSigma_zero (hℱ : ℱ ≤ m₀) {G : (Fin m → Bool) × Ω → X}
    (hG : Integrable G ((signMeasure m).prod μ)) (h0 : ∀ ω, signMean (fun s => G (s, ω)) = 0) :
    ((signMeasure m).prod μ)[G | tailSigma m 0 ℱ] =ᵐ[(signMeasure m).prod μ] 0 := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (tailSigma_le 0 hℱ) hG
    (fun _ _ _ => (integrable_zero _ _ _).integrableOn) (fun B hB _ => ?_)
    (@stronglyMeasurable_zero _ _ (tailSigma m 0 ℱ) _ _).aestronglyMeasurable
  obtain ⟨B', -, rfl⟩ := hB
  have h1 : truncMap Ω 0 ⁻¹' B' =
      (Set.univ : Set (Fin m → Bool)) ×ˢ {ω | ((fun _ => false : Fin m → Bool), ω) ∈ B'} := by
    ext z
    have h2 : truncSigns 0 z.1 = fun _ => false := by
      funext i
      simp [truncSigns]
    simp [truncMap, h2]
  rw [h1, setIntegral_univ_prod hG]
  simp [h0]

end product_condExp

/-! ### Interleaved signs -/

section merge
variable {m : ℕ}

/-- Two vectors of signs, interleaved. -/
def mergeSigns (m : ℕ) : (Fin m → Bool) × (Fin m → Bool) ≃ (Fin (m * 2) → Bool) where
  toFun a n := if (finProdFinEquiv.symm n).2 = 0 then a.1 (finProdFinEquiv.symm n).1
    else a.2 (finProdFinEquiv.symm n).1
  invFun e := (fun i => e (finProdFinEquiv (i, 0)), fun i => e (finProdFinEquiv (i, 1)))
  left_inv a := by simp
  right_inv e := by
    funext n
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective n
    fin_cases j <;> simp

theorem signAvg_merge (F : (Fin (m * 2) → Bool) → ℝ) :
    signAvg F = signAvg fun η => signAvg fun θ => F (mergeSigns m (η, θ)) := by
  simp only [signAvg, ← sum_div, div_div, Fintype.card_fin]
  rw [← (mergeSigns m).sum_comp, Fintype.sum_prod_type, pow_mul, sq]

theorem mergeSigns_even (η θ : Fin m → Bool) (j : Fin m) :
    mergeSigns m (η, θ) (finProdFinEquiv (j, 0)) = η j := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv (j, (0 : Fin 2)))).2 = 0 then
    η (finProdFinEquiv.symm (finProdFinEquiv (j, (0 : Fin 2)))).1 else _) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem mergeSigns_odd (η θ : Fin m → Bool) (j : Fin m) :
    mergeSigns m (η, θ) (finProdFinEquiv (j, 1)) = θ j := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv (j, (1 : Fin 2)))).2 = 0 then _ else
    θ (finProdFinEquiv.symm (finProdFinEquiv (j, (1 : Fin 2)))).1) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem sum_merge {X : Type*} [AddCommGroup X] [Module ℝ X] (η θ : Fin m → Bool) (d : ℕ → X) :
    ∑ n : Fin (m * 2), sgn (mergeSigns m (η, θ) n) • d n.val =
      ∑ j : Fin m, sgn (η j) • d (2 * j.val) + ∑ j : Fin m, sgn (θ j) • d (2 * j.val + 1) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two, mergeSigns_even, mergeSigns_odd]
  have e0 : (finProdFinEquiv (j, (0 : Fin 2))).val = 2 * j.val := by
    rw [finProdFinEquiv_apply_val]; simp
  have e1 : (finProdFinEquiv (j, (1 : Fin 2))).val = 2 * j.val + 1 := by
    rw [finProdFinEquiv_apply_val]; simp [add_comm]
  rw [e0, e1]

end merge

section core
universe u v
variable {Ω : Type u} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {p K : ℝ}

/-- The filtration on the product of the cube of signs with `Ω` that reveals, alternately, the
information of the times `k j` and the signs; from time `2m` on it is constant. -/
def revealing (𝓕 : Filtration ℕ m₀) {m : ℕ} (k : Fin m → ℕ) (hk : Monotone k) :
    Filtration ℕ ((MeasurableSpace.pi : MeasurableSpace (Fin m → Bool)).prod m₀) where
  seq n := tailSigma m ((n + 1) / 2) (if hi : n / 2 < m then 𝓕 (k ⟨n / 2, hi⟩) else m₀)
  mono' a b hab := by
    refine tailSigma_mono (by omega) ?_
    by_cases hb : b / 2 < m
    · have ha : a / 2 < m := by omega
      simp only [ha, hb, dite_eq_left]
      exact 𝓕.mono (hk (by simp only [Fin.mk_le_mk]; omega))
    · simp only [hb, dite_eq_right, not_false_eq_true]
      split_ifs
      · exact 𝓕.le _
      · exact le_rfl
  le' n := by
    refine tailSigma_le _ ?_
    split_ifs
    · exact 𝓕.le _
    · exact le_rfl

/-- The central estimate, for functions of mean zero in the signs. -/
theorem stein_core_of_mean_zero (hp : 1 ≤ p) (h : UpperRandomised.{u, v} p X K)
    (𝓕 : Filtration ℕ m₀) {m : ℕ} {k : Fin m → ℕ}
    (hk : Monotone k) {G : (Fin m → Bool) → Ω → X} (hG : ∀ s, MemLp (G s) (ENNReal.ofReal p) μ)
    (h0 : ∀ ω, signMean (fun s => G s ω) = 0) :
    radMoment p μ (fun j => μ[fun ω => signMean fun s => sgn (s j) • G s ω | 𝓕 (k j)]) ≤
      K ^ p * signAvg fun s => ∫ ω, ‖G s ω‖ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ENNReal) ≤ ENNReal.ofReal p := by simpa using hp
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  let 𝒢 := revealing 𝓕 k hk
  set P := (signMeasure m).prod μ with hP
  let H : (Fin m → Bool) × Ω → X := fun z => G z.1 z.2
  have hH : MemLp H (ENNReal.ofReal p) P := memLp_product hG
  have hHi : Integrable H P := hH.integrable h1p
  -- the martingale generated by `G`; it starts at zero and ends at `G`
  let M : ℕ → (Fin m → Bool) × Ω → X := fun n => P[H | 𝒢 n]
  have hM : NullStart p P 𝒢 M :=
    { martingale := martingale_condExp H 𝒢 P
      moment := fun n => hH.condExp h1p
      start := by
        refine condExp_tailSigma_zero (G := H) ?_ hHi h0
        split_ifs
        · exact 𝓕.le _
        · exact le_rfl }
  have hend : M (m * 2) =ᵐ[P] H := by
    have hfull : 𝒢 (m * 2) = MeasurableSpace.pi.prod m₀ := by
      have c1 : (m * 2 + 1) / 2 = m := by omega
      have c2 : ¬ m * 2 / 2 < m := by omega
      change tailSigma m ((m * 2 + 1) / 2) (if hi : m * 2 / 2 < m then _ else m₀) = _
      rw [dite_eq_right c2, c1, tailSigma_full]
    refine condExp_of_aestronglyMeasurable' (𝒢.le _) ?_ hHi
    rw [hfull]
    exact hHi.aestronglyMeasurable
  let d : ℕ → (Fin m → Bool) × Ω → X := fun n z => M (n + 1) z - M n z
  have hd : ∀ n, MemLp (d n) (ENNReal.ofReal p) P := fun n => (hH.condExp h1p).sub (hH.condExp h1p)
  have key := h hM (m * 2)
  have hR : ∫ z, ‖M (m * 2) z‖ ^ p ∂P = signAvg fun s => ∫ ω, ‖G s ω‖ ^ p ∂μ := by
    have : (fun z => ‖M (m * 2) z‖ ^ p) =ᵐ[P] fun z => ‖H z‖ ^ p := by
      filter_upwards [hend] with z hz
      rw [hz]
    rw [integral_congr_ae this, integral_product (integrable_norm_rpow_of hp0 hH), signMean_real]
  rw [hR] at key
  refine le_trans ?_ key
  unfold radMoment
  -- averages of the even differences
  have hE : ∀ j : Fin m, (fun ω => signMean fun s => sgn (s j) • d (2 * j.val) (s, ω)) =ᵐ[μ]
      μ[fun ω => signMean fun s => sgn (s j) • G s ω | 𝓕 (k j)] := by
    intro j
    have c1 : (2 * j.val + 1 + 1) / 2 = j.val + 1 := by omega
    have c2 : (2 * j.val + 1) / 2 = j.val := by omega
    have c3 : 2 * j.val / 2 = j.val := by omega
    have e1 : 𝒢 (2 * j.val + 1) = tailSigma m (j.val + 1) (𝓕 (k j)) := by
      change tailSigma m _ (if hi : (2 * j.val + 1) / 2 < m then _ else m₀) = _
      simp only [c1, c2, j.isLt, dite_eq_left]
    have e2 : 𝒢 (2 * j.val) = tailSigma m j.val (𝓕 (k j)) := by
      change tailSigma m _ (if hi : 2 * j.val / 2 < m then _ else m₀) = _
      simp only [c2, c3, j.isLt, dite_eq_left]
    have e3 := signMean_condExp_tailSigma (r := j.val + 1) (𝓕.le (k j)) hHi j (Nat.lt_succ_self _)
    refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun ω => ?_) e3
    have e4 : signMean (fun s => sgn (s j) • P[H | tailSigma m j.val (𝓕 (k j))] (s, ω)) = 0 := by
      refine signMean_sgn_smul_eq_zero j _ fun s t hst =>
        eq_of_truncSigns_eq stronglyMeasurable_condExp (funext fun i => ?_) ω
      by_cases hi : i.val < j.val
      · simp only [truncSigns, hi, ite_true]
        exact hst i fun hij => by rw [hij] at hi; exact lt_irrefl _ hi
      · simp only [truncSigns, hi, ite_false]
    have e5 : (fun s => sgn (s j) • d (2 * j.val) (s, ω)) = fun s =>
        sgn (s j) • P[H | tailSigma m (j.val + 1) (𝓕 (k j))] (s, ω) +
          (-1 : ℝ) • (sgn (s j) • P[H | tailSigma m j.val (𝓕 (k j))] (s, ω)) := by
      funext s
      have : d (2 * j.val) (s, ω) = P[H | 𝒢 (2 * j.val + 1)] (s, ω) - P[H | 𝒢 (2 * j.val)] (s, ω) := rfl
      rw [this, e1, e2, smul_sub, neg_one_smul, sub_eq_add_neg]
    simp only [e5]
    rw [signMean_add, signMean_smul, e4, smul_zero, add_zero]
  -- the pointwise convexity estimate
  have hds : ∀ n s, MemLp (fun ω => d n (s, ω)) (ENNReal.ofReal p) μ := fun n s =>
    memLp_section hpne (by simp) (hd n) s
  let Φ : (Fin m → Bool) → (Fin m → Bool) → (Fin m → Bool) → Ω → ℝ := fun η s θ ω =>
    ‖∑ j, sgn (η j) • d (2 * j.val) (s, ω) + ∑ j, sgn (θ j) • d (2 * j.val + 1) (s, ω)‖ ^ p
  have hΦ : ∀ η s θ, Integrable (Φ η s θ) μ := fun η s θ =>
    integrable_norm_rpow_of hp0 ((memLp_finsetSum _ fun j _ => (hds _ s).const_smul _).add
      (memLp_finsetSum _ fun j _ => (hds _ s).const_smul _))
  have hpt : ∀ η : Fin m → Bool, ∫ ω, ‖∑ j, sgn (η j) •
        (μ[fun ω => signMean fun s => sgn (s j) • G s ω | 𝓕 (k j)]) ω‖ ^ p ∂μ ≤
      signAvg fun s => signAvg fun θ => ∫ ω, Φ (fun j => η j == s j) s θ ω ∂μ := by
    intro η
    have f1 : ∀ᵐ ω ∂μ, ‖∑ j, sgn (η j) •
        (μ[fun ω => signMean fun s => sgn (s j) • G s ω | 𝓕 (k j)]) ω‖ ^ p ≤
        signAvg fun s => signAvg fun θ => Φ (fun j => η j == s j) s θ ω := by
      filter_upwards [ae_all_iff.mpr hE] with ω hω
      have g1 : ∑ j, sgn (η j) • (μ[fun ω => signMean fun s => sgn (s j) • G s ω | 𝓕 (k j)]) ω =
          signMean fun s => signMean fun θ : Fin m → Bool =>
            (∑ j, sgn (η j == s j) • d (2 * j.val) (s, ω) + ∑ j, sgn (θ j) • d (2 * j.val + 1) (s, ω)) := by
        have g2 : ∀ s : Fin m → Bool, (signMean fun θ : Fin m → Bool =>
            (∑ j, sgn (η j == s j) • d (2 * j.val) (s, ω) + ∑ j, sgn (θ j) • d (2 * j.val + 1) (s, ω))) =
            ∑ j, sgn (η j) • (sgn (s j) • d (2 * j.val) (s, ω)) := by
          intro s
          rw [signMean_add, signMean_const, signMean_sum]
          simp only [signMean_sgn, sum_const_zero, add_zero, sgn_beq, smul_smul]
        simp only [g2]
        rw [signMean_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [signMean_smul, ← hω j]
      rw [g1]
      exact (norm_signMean_rpow_le hp _).trans (signAvg_mono fun s => norm_signMean_rpow_le hp _)
    have f2 : ∀ s, Integrable (fun ω => signAvg fun θ => Φ (fun j => η j == s j) s θ ω) μ :=
      fun s => integrable_signAvg fun θ => hΦ _ s θ
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
      (integrable_signAvg f2) f1).trans (le_of_eq ?_)
    rw [integral_signAvg f2]
    congr 1
    funext s
    exact integral_signAvg fun θ => hΦ _ s θ
  refine (signAvg_mono hpt).trans (le_of_eq ?_)
  -- rearrangement
  rw [signAvg_comm]
  have f3 : ∀ s : Fin m → Bool, signAvg (fun η => signAvg fun θ => ∫ ω, Φ (fun j => η j == s j) s θ ω ∂μ) =
      signAvg fun η => signAvg fun θ => ∫ ω, Φ η s θ ω ∂μ := fun s =>
    signAvg_twist s fun η => signAvg fun θ => ∫ ω, Φ η s θ ω ∂μ
  simp only [f3]
  rw [signAvg_comm, signAvg_merge]
  congr 1
  funext η
  rw [signAvg_comm]
  congr 1
  funext θ
  have f4 : MemLp (fun z => ∑ n : Fin (m * 2), sgn (mergeSigns m (η, θ) n) • d n.val z)
      (ENNReal.ofReal p) P := memLp_finsetSum _ fun n _ => (hd _).const_smul _
  rw [integral_product (integrable_norm_rpow_of hp0 f4), signMean_real]
  congr 1
  funext s
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Φ]
  rw [sum_merge η θ fun n => d n (s, ω)]

/-- The central estimate. -/
theorem stein_core (hp : 1 ≤ p) (hK : 0 ≤ K) (h : UpperRandomised.{u, v} p X K)
    (𝓕 : Filtration ℕ m₀) {m : ℕ} {k : Fin m → ℕ}
    (hk : Monotone k) {G : (Fin m → Bool) → Ω → X} (hG : ∀ s, MemLp (G s) (ENNReal.ofReal p) μ) :
    radMoment p μ (fun j => μ[fun ω => signMean fun s => sgn (s j) • G s ω | 𝓕 (k j)]) ≤
      K ^ p * signAvg fun s => ∫ ω, ‖G s ω‖ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  -- the odd part
  let G' : (Fin m → Bool) → Ω → X := fun s ω => (2 : ℝ)⁻¹ • (G s ω + (-1 : ℝ) • G (fun i => s i == false) ω)
  have hG' : ∀ s, MemLp (G' s) (ENNReal.ofReal p) μ := fun s =>
    ((hG s).add ((hG _).const_smul (-1 : ℝ))).const_smul _
  have h1 : ∀ ω, signMean (fun s => G' s ω) = 0 := fun ω => by
    simp only [G']
    rw [signMean_smul, signMean_add, signMean_smul,
      signMean_twist (fun _ => false) (fun s => G s ω), neg_one_smul, add_neg_cancel, smul_zero]
  have h2 : ∀ (j : Fin m) (ω : Ω), signMean (fun s => sgn (s j) • G' s ω) =
      signMean fun s => sgn (s j) • G s ω := fun j ω => by
    have h3 := signMean_twist (fun _ => false) (fun s : Fin m → Bool => sgn (s j) • G s ω)
    simp only [sgn_beq, sgn_false, mul_neg, mul_one, neg_smul] at h3
    have h4 : (fun s : Fin m → Bool => sgn (s j) • G' s ω) = fun s =>
        (2 : ℝ)⁻¹ • (sgn (s j) • G s ω + -(sgn (s j) • G (fun i => s i == false) ω)) := by
      funext s
      simp only [G']
      rw [smul_comm, smul_add, neg_one_smul, smul_neg]
    rw [h4, signMean_smul, signMean_add, h3, ← two_smul ℝ, smul_smul]
    norm_num
  have h3 := stein_core_of_mean_zero hp h 𝓕 hk hG' h1
  simp only [h2] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK p))
  -- the norm of the odd part
  have hi : ∀ s, Integrable (fun ω => ‖G s ω‖ ^ p) μ := fun s => integrable_norm_rpow_of hp0 (hG s)
  have h4 : ∀ s, ∫ ω, ‖G' s ω‖ ^ p ∂μ ≤
      2⁻¹ * (∫ ω, ‖G s ω‖ ^ p ∂μ + ∫ ω, ‖G (fun i => s i == false) ω‖ ^ p ∂μ) := by
    intro s
    rw [← integral_add (hi _) (hi _), ← integral_const_mul]
    refine integral_mono (integrable_norm_rpow_of hp0 (hG' s)) (((hi _).add (hi _)).const_mul _) fun ω => ?_
    simp only [G']
    have hc := (convexOn_rpow hp).2
    replace hc := hc (x := ‖G s ω‖) (y := ‖G (fun i => s i == false) ω‖)
      (norm_nonneg _) (norm_nonneg _) (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hc
    refine le_trans ?_ (hc.trans (le_of_eq (by ring)))
    gcongr
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← mul_add]
    gcongr
    refine (norm_add_le _ _).trans ?_
    simp [norm_smul]
  refine (signAvg_mono h4).trans (le_of_eq ?_)
  rw [signAvg_mul_left, signAvg_add,
    signAvg_twist (fun _ => false) (fun s => ∫ ω, ‖G s ω‖ ^ p ∂μ)]
  ring

/-- A finite family of times can be listed in nondecreasing order. -/
theorem exists_monotone_listing {ι : Type*} [Fintype ι] (τ : ι → ℕ) :
    ∃ (m : ℕ) (e : Fin m ≃ ι), Monotone fun j => τ (e j) :=
  ⟨Fintype.card ι, (Tuple.sort (τ ∘ (Fintype.equivFin ι).symm)).trans (Fintype.equivFin ι).symm,
    Tuple.monotone_sort (τ ∘ (Fintype.equivFin ι).symm)⟩

/-- **Bourgain's Stein inequality.** The upper randomised martingale inequality implies the Stein
inequality in the same space `L^p(X)`, with the same constant. The hypothesis cannot hold for `p = 1`
unless `X = 0`, so that the content is the case `1 < p < ∞`. -/
theorem stein_of_upperRandomised (hp : 1 ≤ p) (hK : 0 ≤ K) (h : UpperRandomised.{u, v} p X K) :
    SteinBound.{u, v} p X K := by
  intro Ω m₀ P _ 𝓕 ι _ _ τ g hg
  obtain ⟨m, e, he⟩ := exists_monotone_listing τ
  rw [← radMoment_reindex p P e g, ← radMoment_reindex p P e fun i => P[g i | 𝓕 (τ i)]]
  have h1 := stein_core hp hK h 𝓕 he (G := fun s ω => ∑ i, sgn (s i) • g (e i) ω)
    fun s => memLp_finsetSum _ fun j _ => (hg (e j)).const_smul _
  have h2 : ∀ j, (fun ω => signMean fun s : Fin m → Bool =>
      sgn (s j) • ∑ i, sgn (s i) • g (e i) ω) = g (e j) := by
    intro j
    funext ω
    simp only [smul_sum, smul_smul]
    rw [signMean_sum]
    simp [signMean_sgn_mul]
  simp only [h2] at h1
  exact h1

end core

/-! ### Duality -/

section duality
universe u v
variable {Ω : Type u} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] {p q K : ℝ}

theorem integrable_pairing (hpq : p.HolderConjugate q) {S : Ω → X} {G : Ω → StrongDual ℝ X}
    (hS : MemLp S (ENNReal.ofReal p) μ) (hG : MemLp G (ENNReal.ofReal q) μ) :
    Integrable (fun ω => G ω (S ω)) μ := by
  haveI := hpq.ennrealOfReal
  haveI : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
    ENNReal.HolderConjugate.symm
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.id ℝ (StrongDual ℝ X)).memLp_of_bilin 1 hG hS)

/-- Hölder's inequality for the pairing. -/
theorem abs_integral_pairing_le (hpq : p.HolderConjugate q) {S : Ω → X} {G : Ω → StrongDual ℝ X}
    (hS : MemLp S (ENNReal.ofReal p) μ) (hG : MemLp G (ENNReal.ofReal q) μ) :
    |∫ ω, G ω (S ω) ∂μ| ≤ (∫ ω, ‖S ω‖ ^ p ∂μ) ^ (1 / p) * (∫ ω, ‖G ω‖ ^ q ∂μ) ^ (1 / q) := by
  have h1 := integral_mul_norm_le_Lp_mul_Lq hpq hS.norm hG.norm
  simp only [norm_norm] at h1
  refine le_trans ?_ h1
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · haveI := hpq.ennrealOfReal
    exact hS.norm.integrable_mul hG.norm
  · rw [mul_comm]
    exact (G ω).le_opNorm (S ω)

theorem eLpNorm_eq_ofReal (hp : 0 < p) {E : Type*} [NormedAddCommGroup E] {S : Ω → E}
    (hS : MemLp S (ENNReal.ofReal p) μ) :
    eLpNorm S (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ ω, ‖S ω‖ ^ p ∂μ) ^ (1 / p)) := by
  rw [hS.eLpNorm_eq_integral_rpow_norm (by simpa using hp) (by simp), ENNReal.toReal_ofReal hp.le, one_div]

/-- Functions with values in the dual norm the space `L^p(X)`. -/
theorem norming (hpq : p.HolderConjugate q) {S : Ω → X} (hS : MemLp S (ENNReal.ofReal p) μ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ G : Ω → StrongDual ℝ X, MemLp G (ENNReal.ofReal q) μ →
      ∫ ω, G ω (S ω) ∂μ ≤ C * (∫ ω, ‖G ω‖ ^ q ∂μ) ^ (1 / q)) :
    ∫ ω, ‖S ω‖ ^ p ∂μ ≤ C ^ p := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have h1p : (1 : ENNReal) ≤ ENNReal.ofReal p := by simpa using hpq.lt.le
  have hnn : 0 ≤ ∫ ω, ‖S ω‖ ^ p ∂μ := integral_nonneg fun ω => by positivity
  suffices hs : (∫ ω, ‖S ω‖ ^ p ∂μ) ^ (1 / p) ≤ C by
    calc ∫ ω, ‖S ω‖ ^ p ∂μ = ((∫ ω, ‖S ω‖ ^ p ∂μ) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hnn, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
      _ ≤ C ^ p := by gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨T, hT1, hT2⟩ := hS.exists_simpleFunc_eLpNorm_sub_lt (by simp)
    (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  have hST : MemLp (S - ⇑T) (ENNReal.ofReal p) μ := hS.sub hT2
  have hdiff : (∫ ω, ‖(S - ⇑T) ω‖ ^ p ∂μ) ^ (1 / p) ≤ ε / 2 := by
    rw [eLpNorm_eq_ofReal hp0 hST] at hT1
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hT1).le
  -- a norming function for `T`
  choose φ hφ1 hφ2 using fun x : X => exists_dual_vector'' ℝ x
  let G := T.map fun x => ‖x‖ ^ (p - 1) • φ x
  have hG : MemLp G (ENNReal.ofReal q) μ := G.memLp_of_isFiniteMeasure _ _
  have hGn : ∀ ω, ‖G ω‖ ^ q ≤ ‖T ω‖ ^ p := fun ω => by
    have e1 : (p - 1) * q = p := hpq.sub_one_mul_conj
    calc ‖G ω‖ ^ q ≤ (‖T ω‖ ^ (p - 1)) ^ q := by
          gcongr
          simp only [G, SimpleFunc.map_apply, norm_smul]
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (hφ1 _)
      _ = ‖T ω‖ ^ p := by rw [← Real.rpow_mul (norm_nonneg _), e1]
  set t := ∫ ω, ‖T ω‖ ^ p ∂μ with ht
  have ht0 : 0 ≤ t := integral_nonneg fun ω => by positivity
  have hGt : (∫ ω, ‖G ω‖ ^ q ∂μ) ^ (1 / q) ≤ t ^ (1 / q) := by
    have : ∫ ω, ‖G ω‖ ^ q ∂μ ≤ t :=
      integral_mono (integrable_norm_rpow_of hq0 hG) (integrable_norm_rpow_of hp0 hT2) hGn
    have h0 : 0 ≤ ∫ ω, ‖G ω‖ ^ q ∂μ := integral_nonneg fun ω => by positivity
    gcongr
  have e2 : t = ∫ ω, G ω (S ω) ∂μ - ∫ ω, G ω ((S - ⇑T) ω) ∂μ := by
    rw [← integral_sub (integrable_pairing hpq hS hG) (integrable_pairing hpq hST hG)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, map_sub, sub_sub_cancel, G, SimpleFunc.map_apply,
      _root_.smul_apply, hφ2, smul_eq_mul]
    rcases eq_or_lt_of_le (norm_nonneg (T ω)) with h0 | h0
    · rw [← h0, Real.zero_rpow hp0.ne']
      simp
    · rw [RCLike.ofReal_real_eq_id, id, ← Real.rpow_add_one h0.ne', sub_add_cancel]
  have e3 := h G hG
  have e4 := abs_integral_pairing_le hpq hST hG
  have e5 : t ≤ (C + ε / 2) * t ^ (1 / q) := by
    have e6 : C * (∫ ω, ‖G ω‖ ^ q ∂μ) ^ (1 / q) ≤ C * t ^ (1 / q) := by gcongr
    have e7 : (∫ ω, ‖(S - ⇑T) ω‖ ^ p ∂μ) ^ (1 / p) * (∫ ω, ‖G ω‖ ^ q ∂μ) ^ (1 / q) ≤
        ε / 2 * t ^ (1 / q) := by
      have h0 : 0 ≤ ∫ ω, ‖G ω‖ ^ q ∂μ := integral_nonneg fun ω => by positivity
      gcongr
    have e8 := neg_abs_le (∫ ω, G ω ((S - ⇑T) ω) ∂μ)
    linarith
  have e9 : t ^ (1 / p) ≤ C + ε / 2 := by
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity)]; linarith
    · have : t = t ^ (1 / p) * t ^ (1 / q) := by
        rw [← Real.rpow_add h0]
        have := hpq.inv_add_inv_eq_one
        simp only [one_div, this, Real.rpow_one]
      rw [this] at e5
      exact le_of_mul_le_mul_right (by rw [← this] at e5 ⊢; exact e5) (Real.rpow_pos_of_pos h0 (1 / q))
  -- the triangle inequality
  have e10 : eLpNorm S (ENNReal.ofReal p) μ ≤ eLpNorm (S - ⇑T) (ENNReal.ofReal p) μ +
      eLpNorm T (ENNReal.ofReal p) μ := by
    have := eLpNorm_add_le (f := S - ⇑T) (g := ⇑T) (μ := μ) h1p
    rwa [sub_add_cancel] at this
  rw [eLpNorm_eq_ofReal hp0 hS, eLpNorm_eq_ofReal hp0 hST, eLpNorm_eq_ofReal hp0 hT2,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at e10
  have e11 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp e10
  linarith

variable [CompleteSpace X]

/-- The conditional expectation is self-adjoint. -/
theorem integral_pairing_condExp (hpq : p.HolderConjugate q) {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ m₀)
    {S : Ω → X} {G : Ω → StrongDual ℝ X}
    (hS : MemLp S (ENNReal.ofReal p) μ) (hG : MemLp G (ENNReal.ofReal q) μ) :
    ∫ ω, G ω (μ[S | ℱ] ω) ∂μ = ∫ ω, μ[G | ℱ] ω (S ω) ∂μ := by
  have h1p : (1 : ENNReal) ≤ ENNReal.ofReal p := by simpa using hpq.lt.le
  have h1q : (1 : ENNReal) ≤ ENNReal.ofReal q := by simpa using hpq.symm.lt.le
  have h1 := condExp_bilin_of_aestronglyMeasurable_right (m := ℱ) (μ := μ)
    (ContinuousLinearMap.id ℝ (StrongDual ℝ X)) (f := G) (g := μ[S | ℱ])
    stronglyMeasurable_condExp.aestronglyMeasurable
    (integrable_pairing hpq (hS.condExp h1p) hG) (hG.integrable h1q)
  have h2 := condExp_bilin_of_aestronglyMeasurable_left (m := ℱ) (μ := μ)
    (ContinuousLinearMap.id ℝ (StrongDual ℝ X)) (f := μ[G | ℱ]) (g := S)
    stronglyMeasurable_condExp.aestronglyMeasurable
    (integrable_pairing hpq hS (hG.condExp h1q)) (hS.integrable h1p)
  have h3 := integral_congr_ae (h1.trans h2.symm)
  rw [integral_condExp hℱ, integral_condExp hℱ] at h3
  exact h3

/-- **Stein's inequality by duality** (real scalars). If the dual space satisfies the upper randomised
martingale inequality with the conjugate exponent `q`, then the Stein inequality holds in `L^p(X)`,
for all filtrations and with the same constant. -/
theorem stein_of_dual_real (hpq : p.HolderConjugate q) (hK : 0 ≤ K)
    (h : UpperRandomised.{u, v} q (StrongDual ℝ X) K) : SteinBound.{u, v} p X K := by
  intro Ω m₀ μ _ 𝓕 ι _ _ τ φ hφ
  obtain ⟨m, e, he⟩ := exists_monotone_listing τ
  rw [← radMoment_reindex p μ e φ, ← radMoment_reindex p μ e fun i => μ[φ i | 𝓕 (τ i)]]
  -- the reordered family
  let k : Fin m → ℕ := fun j => τ (e j)
  have hk : Monotone k := he
  let f : Fin m → Ω → X := fun j => φ (e j)
  have hf : ∀ j, MemLp (f j) (ENNReal.ofReal p) μ := fun j => hφ (e j)
  change radMoment p μ (fun j => μ[f j | 𝓕 (k j)]) ≤ K ^ p * radMoment p μ f
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have h1p : (1 : ENNReal) ≤ ENNReal.ofReal p := by simpa using hpq.lt.le
  have h1q : (1 : ENNReal) ≤ ENNReal.ofReal q := by simpa using hpq.symm.lt.le
  have hqne : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  set P := (signMeasure m).prod μ with hP
  let S : (Fin m → Bool) × Ω → X := fun z => ∑ j, sgn (z.1 j) • (μ[f j | 𝓕 (k j)]) z.2
  let R : (Fin m → Bool) × Ω → X := fun z => ∑ j, sgn (z.1 j) • f j z.2
  have hSs : ∀ s : Fin m → Bool, MemLp (fun ω => S (s, ω)) (ENNReal.ofReal p) μ := fun s =>
    memLp_finsetSum _ fun j _ => ((hf j).condExp h1p).const_smul (sgn (s j))
  have hRs : ∀ s : Fin m → Bool, MemLp (fun ω => R (s, ω)) (ENNReal.ofReal p) μ := fun s =>
    memLp_finsetSum _ fun j _ => (hf j).const_smul (sgn (s j))
  have hS : MemLp S (ENNReal.ofReal p) P := memLp_product (G := fun s ω => S (s, ω)) hSs
  have hR : MemLp R (ENNReal.ofReal p) P := memLp_product (G := fun s ω => R (s, ω)) hRs
  set N := ∫ z, ‖R z‖ ^ p ∂P with hN
  have hN0 : 0 ≤ N := integral_nonneg fun z => by positivity
  have hmain := norming hpq hS (C := K * N ^ (1 / p)) (by positivity) fun G hG => by
    have hGs := memLp_section hqne (by simp) hG
    let g : Fin m → Ω → StrongDual ℝ X := fun j ω => signMean fun s => sgn (s j) • G (s, ω)
    have hg : ∀ j, MemLp (g j) (ENNReal.ofReal q) μ := fun j => by
      simp only [g, signMean]
      have h1 : MemLp (fun ω => ∑ s : Fin m → Bool, sgn (s j) • G (s, ω)) (ENNReal.ofReal q) μ :=
        memLp_finsetSum _ fun s _ => (hGs s).const_smul (sgn (s j))
      exact h1.const_smul (((2 : ℝ) ^ Fintype.card (Fin m))⁻¹)
    let W : (Fin m → Bool) × Ω → StrongDual ℝ X := fun z => ∑ j, sgn (z.1 j) • (μ[g j | 𝓕 (k j)]) z.2
    have hWs : ∀ s : Fin m → Bool, MemLp (fun ω => W (s, ω)) (ENNReal.ofReal q) μ := fun s =>
      memLp_finsetSum _ fun j _ => ((hg j).condExp h1q).const_smul (sgn (s j))
    have hW : MemLp W (ENNReal.ofReal q) P := memLp_product (G := fun s ω => W (s, ω)) hWs
    -- the pairing of `G` with a signed sum
    have a1 : ∫ z, G z (S z) ∂P = ∑ j, ∫ ω, g j ω (μ[f j | 𝓕 (k j)] ω) ∂μ := by
      rw [integral_product (integrable_pairing hpq hS hG),
        ← integral_signMean fun s => integrable_pairing hpq (hSs s) (hGs s),
        ← integral_finsetSum _ fun j _ => integrable_pairing hpq ((hf j).condExp h1p) (hg j)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [S, g, map_sum, map_smul]
      rw [signMean_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [signMean, _root_.sum_apply]
    -- the pairing of `W` with the original sum
    have a2 : ∫ z, W z (R z) ∂P = ∑ j, ∫ ω, (μ[g j | 𝓕 (k j)] ω) (f j ω) ∂μ := by
      rw [integral_product (integrable_pairing hpq hR hW),
        ← integral_signMean fun s => integrable_pairing hpq (hRs s) (hWs s),
        ← integral_finsetSum _ fun j _ => integrable_pairing hpq (hf j) ((hg j).condExp h1q)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      have b1 : ∀ s : Fin m → Bool, W (s, ω) (R (s, ω)) =
          ∑ j, ∑ i, (sgn (s j) * sgn (s i)) • (μ[g j | 𝓕 (k j)] ω) (f i ω) := by
        intro s
        simp only [W, R, map_sum, map_smul, _root_.sum_apply,
          _root_.smul_apply, smul_eq_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
      simp only [b1, signMean_sum, signMean_sgn_mul]
      simp
    have a3 : ∫ z, G z (S z) ∂P = ∫ z, W z (R z) ∂P := by
      rw [a1, a2]
      exact sum_congr rfl fun j _ => integral_pairing_condExp hpq (𝓕.le _) (hf j) (hg j)
    have a4 : ∫ z, ‖W z‖ ^ q ∂P ≤ K ^ q * ∫ z, ‖G z‖ ^ q ∂P := by
      have := stein_core hpq.symm.lt.le hK h 𝓕 hk (G := fun s ω => G (s, ω)) hGs
      rw [integral_product (integrable_norm_rpow_of hq0 hW), signMean_real,
        integral_product (integrable_norm_rpow_of hq0 hG), signMean_real]
      exact this
    have hG0 : 0 ≤ ∫ z, ‖G z‖ ^ q ∂P := integral_nonneg fun z => by positivity
    have hW0 : 0 ≤ ∫ z, ‖W z‖ ^ q ∂P := integral_nonneg fun z => by positivity
    have a5 : (∫ z, ‖W z‖ ^ q ∂P) ^ (1 / q) ≤ K * (∫ z, ‖G z‖ ^ q ∂P) ^ (1 / q) := by
      calc _ ≤ (K ^ q * ∫ z, ‖G z‖ ^ q ∂P) ^ (1 / q) := by gcongr
        _ = _ := by
            rw [Real.mul_rpow (by positivity) hG0, ← Real.rpow_mul hK, one_div, mul_inv_cancel₀ hq0.ne',
              Real.rpow_one]
    calc ∫ z, G z (S z) ∂P ≤ |∫ z, W z (R z) ∂P| := by rw [a3]; exact le_abs_self _
      _ ≤ N ^ (1 / p) * (∫ z, ‖W z‖ ^ q ∂P) ^ (1 / q) := abs_integral_pairing_le hpq hR hW
      _ ≤ N ^ (1 / p) * (K * (∫ z, ‖G z‖ ^ q ∂P) ^ (1 / q)) := by gcongr
      _ = _ := by ring
  rw [Real.mul_rpow hK (by positivity), ← Real.rpow_mul hN0, one_div, inv_mul_cancel₀ hp0.ne',
    Real.rpow_one, hN, integral_product (integrable_norm_rpow_of hp0 hS), signMean_real,
    integral_product (integrable_norm_rpow_of hp0 hR), signMean_real] at hmain
  exact hmain

/-- **Stein's inequality by duality.** The same statement with the dual over `𝕜 = ℝ` or `𝕜 = ℂ`. -/
theorem stein_of_dual (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X]
    (hpq : p.HolderConjugate q) (hK : 0 ≤ K) (h : UpperRandomised.{u} q (StrongDual 𝕜 X) K) :
    SteinBound.{u, v} p X K :=
  stein_of_dual_real hpq hK (UpperRandomised.comap
    (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := X)).toLinearIsometry h)

end duality

/-- **Stein's inequality in Hilbert spaces**, with the constant `p* - 1`, without any hypothesis. -/
theorem hilbert_stein.{u, v} {p : ℝ} (hp : 1 < p) (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : SteinBound.{u, v} p H (burkholderConst p) :=
  stein_of_upperRandomised hp.le (burkholderConst_nonneg hp)
    (hilbert_transformBound hp H).upperRandomised

end SteinAndFourier
