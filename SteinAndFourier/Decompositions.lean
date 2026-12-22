import SteinAndFourier.WeakType

/-!
# Fourier decompositions over intervals: definitions

Trigonometric polynomials on the circle and inverse Fourier transforms of smooth compactly supported
functions on the line, with values in a complex normed space, together with the `ℓ^q (L^p)` estimates for
decompositions of the frequencies into intervals.
-/

open Finset MeasureTheory

namespace SteinAndFourier

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The trigonometric polynomial with coefficients `c` and frequencies in `S`. -/
noncomputable def trigPoly (S : Finset ℤ) (c : ℤ → X) (t : ℝ) : X := ∑ n ∈ S, expi (n * t) • c n

theorem continuous_trigPoly (S : Finset ℤ) (c : ℤ → X) : Continuous (trigPoly S c) := by
  unfold trigPoly
  have := continuous_expi
  fun_prop

theorem norm_trigPoly_le (S : Finset ℤ) (c : ℤ → X) (t : ℝ) : ‖trigPoly S c t‖ ≤ ∑ n ∈ S, ‖c n‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_smul, norm_expi, one_mul]

/-- The inverse Fourier transform of the restriction of `g` to the set `J`. -/
noncomputable def linePart (J : Set ℝ) (g : ℝ → X) (x : ℝ) : X := ∫ ξ in J, expi (x * ξ) • g ξ

/-- The `p`-th power of the norm in `L^p` of the circle. -/
noncomputable def circlePow (p : ℝ) (f : ℝ → X) : ℝ := ∫ t, ‖f t‖ ^ p ∂circ

/-- The `p`-th power of the norm in `L^p` of the line. -/
noncomputable def linePow (p : ℝ) (f : ℝ → X) : ℝ := ∫ x, ‖f x‖ ^ p

/-- The lower `ℓ^q (L^p)` decomposition on the circle with constant `L`: for all finite families of
pairwise disjoint intervals of integers and all trigonometric polynomials `f`,
`(∑ᵢ ‖D_{Iᵢ} f‖_p ^ q) ≤ L ^ q ‖f‖_p ^ q`. -/
def LowerCircle (q p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (L : ℝ) : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℤ), (∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
    ∀ (S : Finset ℤ) (c : ℤ → X),
      ∑ i, circlePow p (trigPoly (S ∩ Ico (a i) (b i)) c) ^ (q / p) ≤
        L ^ q * circlePow p (trigPoly S c) ^ (q / p)

/-- The upper `ℓ^q (L^p)` decomposition on the circle with constant `U`: for all finite families of
pairwise disjoint intervals of integers and all trigonometric polynomials `f` with frequencies in the
union, `‖f‖_p ^ q ≤ U ^ q ∑ᵢ ‖D_{Iᵢ} f‖_p ^ q`. -/
def UpperCircle (q p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (U : ℝ) : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℤ), (∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
    ∀ (S : Finset ℤ) (c : ℤ → X), (∀ n ∈ S, ∃ i, n ∈ Ico (a i) (b i)) →
      circlePow p (trigPoly S c) ^ (q / p) ≤
        U ^ q * ∑ i, circlePow p (trigPoly (S ∩ Ico (a i) (b i)) c) ^ (q / p)

/-- The lower `ℓ^q (L^p)` decomposition on the line with constant `L`, for finite families of pairwise
disjoint bounded intervals and functions with a smooth compactly supported Fourier transform `g`. -/
def LowerLine (q p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (L : ℝ) : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℝ),
    (∀ i j, i ≠ j → Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))) →
    ∀ g : ℝ → X, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ∑ i, linePow p (linePart (Set.Ico (a i) (b i)) g) ^ (q / p) ≤
        L ^ q * linePow p (linePart Set.univ g) ^ (q / p)

/-- The upper `ℓ^q (L^p)` decomposition on the line with constant `U`, for finite families of pairwise
disjoint bounded intervals that cover the support of the Fourier transform. -/
def UpperLine (q p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (U : ℝ) : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℝ),
    (∀ i j, i ≠ j → Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))) →
    ∀ g : ℝ → X, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      (∀ ξ, g ξ ≠ 0 → ∃ i, ξ ∈ Set.Ico (a i) (b i)) →
      linePow p (linePart Set.univ g) ^ (q / p) ≤
        U ^ q * ∑ i, linePow p (linePart (Set.Ico (a i) (b i)) g) ^ (q / p)

end SteinAndFourier
