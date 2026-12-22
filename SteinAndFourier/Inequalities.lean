import SteinAndFourier.Signs

/-!
# Inequalities for martingales in a Banach space

The spaces of this file are described by properties of the martingales with values in them. A test
object is a martingale in the sense of Mathlib that starts at zero and is bounded in `L^p` at every
time (`NullStart`). The increment at time `j` is `f (j + 1) - f j`.

* `TransformBound p X K`: multiplication of the increments by numbers of modulus at most one.
* `UpperRandomised p X K`: multiplication of the increments by independent signs, on average.
* `SteinBound p X K`: conditional expectations of a randomised finite family.

The last one is expressed through the randomised moment `radMoment` of a family with an arbitrary
finite index set, so that no order of the family plays a role.
-/

open Finset MeasureTheory

namespace SteinAndFourier

section objects
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A martingale in `L^p(X)` whose value at time zero vanishes. -/
structure NullStart (p : ℝ) (P : Measure Ω) (𝓕 : Filtration ℕ m₀) (f : ℕ → Ω → X) : Prop where
  martingale : Martingale f 𝓕 P
  moment : ∀ n, MemLp (f n) (ENNReal.ofReal p) P
  start : f 0 =ᵐ[P] 0

/-- The average over the signs of the `p`-th moment of the signed sums of a finite family. -/
noncomputable def radMoment {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (P : Measure Ω)
    (f : ι → Ω → X) : ℝ :=
  signAvg fun s : ι → Bool => ∫ ω, ‖∑ i, sgn (s i) • f i ω‖ ^ p ∂P

/-- The martingale obtained by multiplying the increments of `f` by the numbers `c j`. -/
def transform (c : ℕ → ℝ) (f : ℕ → Ω → X) (n : ℕ) (ω : Ω) : X :=
  ∑ j ∈ range n, c j • (f (j + 1) ω - f j ω)

/-- The randomised moment does not depend on the enumeration of the family. -/
theorem radMoment_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : ℝ) (P : Measure Ω) (e : κ ≃ ι) (f : ι → Ω → X) :
    radMoment p P (fun k => f (e k)) = radMoment p P f := by
  rw [radMoment, radMoment, ← signAvg_equiv (e.arrowCongr (Equiv.refl Bool))]
  refine congrArg signAvg (funext fun s => integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
  simp only
  rw [← Equiv.sum_comp e]
  simp [Equiv.arrowCongr]

/-- A linear isometry preserves the randomised moment. -/
theorem radMoment_isometry {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (p : ℝ) (P : Measure Ω) (J : X →ₗᵢ[ℝ] Y) (f : ι → Ω → X) :
    radMoment p P (fun i ω => J (f i ω)) = radMoment p P f := by
  simp only [radMoment, ← map_smul, ← map_sum, J.norm_map]

variable [CompleteSpace X] {𝓕 : Filtration ℕ m₀} {P : Measure Ω} {f : ℕ → Ω → X}

/-- The increments of a martingale have conditional expectation zero. -/
theorem condExp_increment (hf : Martingale f 𝓕 P) (n : ℕ) :
    P[fun ω => f (n + 1) ω - f n ω | 𝓕 n] =ᵐ[P] 0 := by
  have h1 := condExp_sub (hf.integrable (n + 1)) (hf.integrable n) (𝓕 n)
  filter_upwards [h1, hf.condExp_ae_eq (Nat.le_succ n), hf.condExp_ae_eq (le_refl n)] with ω a b c
  change (P[f (n + 1) - f n | 𝓕 n]) ω = 0
  rw [a, Pi.sub_apply, b, c, sub_self]

/-- A transform of a martingale is a martingale. -/
theorem martingale_transform [IsFiniteMeasure P] (c : ℕ → ℝ) (hf : Martingale f 𝓕 P) :
    Martingale (transform c f) 𝓕 P := by
  have hstep : ∀ n, transform c f (n + 1) - transform c f n =
      c n • fun ω => f (n + 1) ω - f n ω := fun n => by
    funext ω
    simp [transform, sum_range_succ]
  refine martingale_of_condExp_sub_eq_zero_nat (fun n => ?_) (fun n => ?_) fun n => ?_
  · refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
    have hj' : j + 1 ≤ n := mem_range.mp hj
    exact (((hf.stronglyMeasurable (j + 1)).mono (𝓕.mono hj')).sub
      ((hf.stronglyMeasurable j).mono (𝓕.mono (by omega)))).const_smul (c j)
  · exact integrable_finsetSum _ fun j _ => ((hf.integrable (j + 1)).sub (hf.integrable j)).smul (c j)
  · rw [hstep]
    refine (condExp_smul (c n) _ (𝓕 n)).trans ?_
    filter_upwards [condExp_increment hf n] with ω h
    simp [h]

/-- The image of a test martingale under a linear isometry is a test martingale. -/
theorem NullStart.map [IsFiniteMeasure P] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {p : ℝ} (J : X →ₗᵢ[ℝ] Y) (h : NullStart p P 𝓕 f) :
    NullStart p P 𝓕 fun n ω => J (f n ω) where
  martingale := by
    refine ⟨fun n => J.continuous.comp_stronglyMeasurable (h.martingale.stronglyMeasurable n),
      fun i j hij => ?_⟩
    have h1 := J.toContinuousLinearMap.comp_condExp_comm (m := 𝓕 i) (h.martingale.integrable j)
    refine Filter.EventuallyEq.trans h1.symm ?_
    filter_upwards [h.martingale.condExp_ae_eq hij] with ω hω
    simp [hω]
  moment n := (h.moment n).of_le
    (J.continuous.comp_aestronglyMeasurable (h.moment n).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => (J.norm_map _).le)
  start := by
    filter_upwards [h.start] with ω hω
    simp [hω]

end objects

/-! ### The three properties of a Banach space -/

section properties
universe u v
variable (p : ℝ) (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (K : ℝ)

/-- Transforms of null-start martingales by numbers of modulus at most one are bounded in `L^p(X)`
with constant `K`. -/
def TransformBound : Prop :=
  ∀ ⦃Ω : Type u⦄ ⦃m₀ : MeasurableSpace Ω⦄ ⦃P : Measure Ω⦄ [IsProbabilityMeasure P]
    ⦃𝓕 : Filtration ℕ m₀⦄ ⦃f : ℕ → Ω → X⦄, NullStart p P 𝓕 f →
    ∀ c : ℕ → ℝ, (∀ j, |c j| ≤ 1) →
      ∀ n, ∫ ω, ‖transform c f n ω‖ ^ p ∂P ≤ K ^ p * ∫ ω, ‖f n ω‖ ^ p ∂P

/-- The upper randomised martingale inequality in `L^p(X)` with constant `K`: the randomised moment of
the first `n` increments of a null-start martingale is controlled by its value at time `n`. -/
def UpperRandomised : Prop :=
  ∀ ⦃Ω : Type u⦄ ⦃m₀ : MeasurableSpace Ω⦄ ⦃P : Measure Ω⦄ [IsProbabilityMeasure P]
    ⦃𝓕 : Filtration ℕ m₀⦄ ⦃f : ℕ → Ω → X⦄, NullStart p P 𝓕 f →
    ∀ n, radMoment p P (fun (j : Fin n) ω => f (j + 1) ω - f j ω) ≤ K ^ p * ∫ ω, ‖f n ω‖ ^ p ∂P

/-- The Stein inequality in `L^p(X)` with constant `K`: conditional expectations at the times `τ i` of
a finite family `g i` do not increase the randomised moment by more than the factor `K ^ p`. -/
def SteinBound : Prop :=
  ∀ ⦃Ω : Type u⦄ ⦃m₀ : MeasurableSpace Ω⦄ ⦃P : Measure Ω⦄ [IsProbabilityMeasure P]
    (𝓕 : Filtration ℕ m₀) ⦃ι : Type⦄ [Fintype ι] [DecidableEq ι] (τ : ι → ℕ) ⦃g : ι → Ω → X⦄,
    (∀ i, MemLp (g i) (ENNReal.ofReal p) P) →
      radMoment p P (fun i => P[g i | 𝓕 (τ i)]) ≤ K ^ p * radMoment p P g

variable {p X K}

/-- A bound for all transforms implies the randomised inequality, by averaging. -/
theorem TransformBound.upperRandomised (h : TransformBound.{u, v} p X K) :
    UpperRandomised.{u, v} p X K := by
  intro Ω m₀ P _ 𝓕 f hf n
  rw [radMoment, ← signAvg_const (ι := Fin n) (K ^ p * ∫ ω, ‖f n ω‖ ^ p ∂P)]
  refine signAvg_mono fun s => ?_
  let c : ℕ → ℝ := fun j => if h : j < n then sgn (s ⟨j, h⟩) else 0
  have hc : ∀ j, |c j| ≤ 1 := fun j => by
    by_cases h : j < n
    · simp only [c, h, dite_eq_left, abs_sgn, le_refl]
    · simp [c, h]
  have e : ∀ ω, transform c f n ω = ∑ j : Fin n, sgn (s j) • (f (j + 1) ω - f j ω) := fun ω => by
    rw [transform, ← Fin.sum_univ_eq_sum_range (fun j => c j • (f (j + 1) ω - f j ω)) n]
    exact sum_congr rfl fun j _ => by simp [c]
  simpa only [e] using h hf c hc n

/-- The randomised inequality is inherited along linear isometries. -/
theorem UpperRandomised.comap {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : X →ₗᵢ[ℝ] Y) (h : UpperRandomised.{u} p Y K) : UpperRandomised.{u, v} p X K := by
  intro Ω m₀ P _ 𝓕 f hf n
  have h1 := h (hf.map J) n
  have h2 : (fun (j : Fin n) ω => J (f (j + 1) ω) - J (f j ω)) =
      fun (j : Fin n) ω => J (f (j + 1) ω - f j ω) := by
    funext j ω
    rw [map_sub]
  rw [h2, radMoment_isometry p P J fun (j : Fin n) ω => f (j + 1) ω - f j ω] at h1
  simpa only [J.norm_map] using h1

end properties

end SteinAndFourier
