# Stein's inequality from randomised martingale estimates, and interval decompositions of Fourier series and integrals

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/unconditional_stein_umd_and_fourier_decompositions.pdf` by Dmitry Serikov.

## Status of the theorems

Theorem numbers are those of the paper. The problems are those of Section 5 of C. Deng, E. Lorist and M. Veraar,
*Strongly Kreiss bounded operators in UMD Banach spaces*, numbered as in arXiv:2311.01436.

| Theorem | Statement | Verified in Lean 4 | Proved on paper only |
|---|---|---|---|
| 1.1 | Kahane–Khintchine, Burkholder and Stein inequalities | all parts | – |
| 1.3 (Problem 5.2) | decompositions on the circle and on the line are equivalent, with equal constants, `1 < p < ∞` | all partitions of `ℤ` into intervals ⇔ finite families of bounded intervals of `ℝ`, `q < ∞` | infinite partitions of `ℝ` (Proposition 6.5); `q = ∞` |
| 1.4 (Problem 5.3), circle | lower `ℓ^{p'}(L^p)` and upper `ℓ^p(L^{p'})` decompositions of scalar functions, `1 < p < 2` | in full, for all partitions of `ℤ` into intervals, infinite ones and half-lines included | – |
| 1.4, line | the same on `ℝ` | finite families of bounded intervals | infinite partitions of `ℝ` |
| 1.5 (Problem 5.4) | endpoint extrapolation of the decompositions for UMD spaces | – | Section 7 |
| 1.6 | variation of the reciprocal Poisson windows | in full | – |

## Results

**Probabilistic inequalities.**

* *Kahane–Khintchine.* For a Rademacher sum `S` in any normed space, `0 < q < ∞` and `1 ≤ p < ∞`,
  `‖S‖_p ≤ 3p · 8^(1/q) · ‖S‖_q`. The proof uses `P(‖S‖ > s + t) ≤ 4 P(‖S‖ > s) P(‖S‖ > t)` for `s, t ≥ 0`.
* *Burkholder.* For martingales `f`, `g` in `L^p(H)`, `H` a Hilbert space, `1 < p < ∞`, on an arbitrary filtered
  probability space, with `‖g 0‖ ≤ ‖f 0‖` and `‖g (n+1) − g n‖ ≤ ‖f (n+1) − f n‖`, one has `‖g n‖_p ≤ (p* − 1) ‖f n‖_p`,
  where `p* − 1 = max{p − 1, 1/(p − 1)}`. The constant is the optimal one of Burkholder; its optimality is not proved here.
* *Stein.* If a Banach space `X` satisfies the upper randomised martingale inequality in `L^p` with constant `K`,
  `1 < p < ∞`, then Stein's inequality holds in `L^p(X)` with constant `K`, for all filtrations and all indices.
  If `X*` satisfies it in `L^{p'}` with constant `K`, then Stein's inequality holds in `L^p(X)` with constant `K`.
  For Hilbert spaces this gives Stein's inequality with constant `p* − 1` without any hypothesis. (The formal statement
  allows `p = 1`, but there the hypothesis fails in every nonzero space.)

These three results are classical. Formal proofs exist also in the public library
[TauCeti](https://github.com/TauCetiProject/TauCeti) (revision `98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0`, directory
`TauCeti`): Kahane's inequality for all exponents (`rademacherMoment_le_kahaneConst_mul`,
`Analysis/Normed/Module/RademacherSum/Kahane.lean`), Burkholder's scalar majorant (`mul_burkholderPhi_le`,
`Analysis/SpecialFunctions/Pow/Burkholder/Basic.lean`), differential subordination in Hilbert spaces
(`eLpNorm_le_of_differential_subordination`, `Probability/Martingale/Subordination/Basic.lean`) and Stein's inequality
with the same constant (`RandomBound.rademacherELpNorm_le_of_isRelativeCondExp`,
`Analysis/Normed/Module/UMD/Randomized/Stein.lean`). The last two are in part more general than the statements here. The proofs in this repository depend on Mathlib only and are included to keep the development self-contained.

**Decompositions of the frequencies into intervals** (in the sense of Deng, Lorist and Veraar, arXiv:2311.01436).

* For `1 < p < ∞` the upper and lower `ℓ^q(L^p)` decompositions on the circle and on the line are equivalent, with equal
  constants.
* For `1 < p < 2` the scalar field has lower `ℓ^{p'}(L^p)` and upper `ℓ^p(L^{p'})` decompositions, with explicit constants.
  On the circle this is verified in Lean for all partitions of `ℤ` into intervals, as in Definition 2.2 of that paper.
* The extrapolation theorem of Deng, Lorist and Veraar for UMD spaces holds in the endpoint case (paper only).

**Reciprocal Poisson windows.** The sequences in the appendix of arXiv:2311.01436 have variation at most `2e⁴/5 < 22` for
all `n ≥ 2`, with equality for `n = 4`; the bound there is 978.

## What is formalised

| Module | Content |
|---|---|
| `Signs` | averages over finitely many signs |
| `KahaneKhintchine` | `levy_inequality`, `kahane_tail_inequality`, `kahane_khintchine`, `radNorm_le_second`, `radNorm_second_le` |
| `Inequalities` | the properties `TransformBound`, `UpperRandomised`, `SteinBound` of a Banach space |
| `Burkholder` | `burkholder_subordinate`, `hilbert_transformBound`, `hilbert_transformBound_complex` |
| `SteinInequality` | `stein_core`, `stein_of_upperRandomised`, `stein_of_dual`, `hilbert_stein` |
| `PoissonVariation` | `windowRecip_bounds`, `windowRecip_attained`, `seqVariation_lt` |
| `WeakType` | `weak_specSum`, the weak type (1,1) estimate for partial sums, constant 64 |
| `Decompositions` | the definitions `LowerCircle`, `UpperCircle`, `LowerLine`, `UpperLine` |
| `Endpoint` | `lowerCircle_endpoint`, `upperCircle_endpoint` |
| `CircleLine` | `lowerLine_iff_lowerCircle`, `upperLine_iff_upperCircle` |
| `EndpointLine` | `lowerLine_endpoint`, `upperLine_endpoint` |
| `Partitions` | `LowerPartition`, `UpperPartition`, `lowerPartition_iff_lowerCircle`, `upperPartition_iff_upperCircle`, `lowerPartition_endpoint`, `upperPartition_endpoint`, `lowerLine_iff_lowerPartition`, `upperLine_iff_upperPartition`; for families with any index type `lowerCircle_endpoint_anyPartition`, `upperCircle_endpoint_anyPartition` |

None of the formal statements assumes a result from the literature. The hypotheses `UpperRandomised p X K` in
`stein_of_upperRandomised` and `UpperRandomised q (StrongDual 𝕜 X) K` in `stein_of_dual` are properties of the space;
by `hilbert_transformBound` and `TransformBound.upperRandomised` they are satisfied by every Hilbert space with
`K = p* − 1`, `1 < p < ∞`, and `hilbert_stein` is the resulting unconditional statement.

The choice of these properties and the generality of their formulation are taken from the hypotheses of the Lean
development accompanying arXiv:2612.17125 (J. van Neerven): `UpperRandomised` corresponds to `SideBound` with
`upper = true` (and `GeneralTestBound` for `p = 2`), `SteinBound` to `GeneralSteinLp` (and `GeneralSteinBound` for `p = 2`),
`TransformBound` to `DetBound`. The definitions here are written in terms of the martingales and filtrations of Mathlib;
the differences are described in Section 4 of the paper. No proof of that development is used.

On the circle the decompositions are formalised for arbitrary partitions of `ℤ` into intervals (nonempty order-connected
sets, half-lines included), for `0 < q < ∞` and with sums and norms in `[0, ∞]`, so that divergent sums are covered. This is proved to be equivalent, with the same constant, to the estimate for finite families of pairwise
disjoint bounded half-open intervals, and it implies the estimate for disjoint families of intervals with any index type,
where empty intervals are admitted. On the line the decompositions are formalised for finite families of pairwise disjoint
bounded half-open intervals and `0 < q < ∞`; the functions are those whose Fourier transform is smooth with compact
support, and in the upper estimates the intervals cover the frequencies of the function.

## What is not formalised

* The passage from finite families to arbitrary partitions of the line into intervals of positive length, the case
  `q = ∞`, and the example with one-point intervals.
* The extrapolation theorem at the endpoint for UMD spaces (Theorem 1.5, Section 7 of the paper).
* Extrapolation in `p` for the one-sided randomised inequalities and for Stein's inequality, and the passage from dyadic to
  general filtrations. Three of the seven literature hypotheses in the formal statement of Theorem 2.1 in the Lean
  development accompanying arXiv:2612.17125 are of this kind (`GarlingExponents`, `SteinExponents`,
  `DyadicToGeneralSteinLp`) and are not proved here; the other four are special cases of the theorems above. The
  comparison is made on paper; no code from that development is used.
* The limit of the variation of the Poisson windows as `n → ∞`, and the numerical observations.

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake env lean scripts/EnvironmentInventory.lean | python3 scripts/declaration_inventory.py
```

The last command compares the declarations in the compiled library with `AxiomAudit.lean` and with the names annotated in
the paper; there are 384 of them. The checks in `scripts/verify_stein_fourier_decompositions.py` need numpy, and their output is stored next to them.

## License

Apache-2.0.
