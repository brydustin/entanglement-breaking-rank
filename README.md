# Entanglement breaking rank and powers of quantum channels

An Isabelle/HOL formalization about the maps

Φ_t(X) = Tr(X) I + t X on the d × d complex matrices, −1/d ≤ t ≤ 1,

and about the operator systems of powers of quantum channels.

The **entanglement breaking rank** of Φ is the least number of rank-one matrices R_k with Φ(X) = Σ_k R_k X R_k\*.
For Φ_t and d ≥ 2 it is at least d². The main question is for which t it equals d².

## Main results

### Entanglement breaking rank

| Result | Theorem | Theory |
|---|---|---|
| d = 4: the rank is at least 17 for −1/4 ≤ t < 1, t ≠ 0 | `entanglement_breaking_rank_four` | `Rank_Bounds` |
| d = 4: the rank is 16 at t = 0 and at t = 1 | `rank_sixteen_dimension_four` | `Sic_Dimension_Four` |
| d = 2ⁿ ≥ 8: the rank is d² for 0 ≤ t ≤ 4/(d − 4) | `entanglement_breaking_rank_power_of_two` | `Powers_Of_Two` |
| d = 8: the rank is 64 for 0 ≤ t ≤ 1 | `entanglement_breaking_rank_eight` | `Powers_Of_Two` |
| d = 2 and d = 3: the rank is d² for −1/d ≤ t ≤ 1 | `entanglement_breaking_rank_two`, `entanglement_breaking_rank_three` | `Dimension_Two`, `Dimension_Three` |
| d = 5: no transitive decomposition with 25 terms for −1/5 ≤ t < 1, t ≠ 0 | `no_transitive_decomposition` | `Dimension_Five/Transitive_Decompositions` |
| The rank at t = 1 is d² if and only if a SIC exists in dimension d | `square_rank_iff_sic` | `Square_Rank_At_One` |
| Φ is entanglement breaking (all outputs of id ⊗ Φ are separable) if and only if it has Kraus operators of rank one | `entanglement_breaking_iff_rank_one_kraus` | `Separable_Outputs` |
| For d ≥ 2, Φ_t is entanglement breaking if and only if −1/d ≤ t ≤ 1 | `depolarizing_entanglement_breaking_iff` | `Separable_Outputs` |
| From a SIC: a path of unital channels from Φ₀/d to Φ₁/(d + 1) with rank at most d² | `channel_path` | `Channel_Paths` |
| A SIC in dimension four, by 16 explicit vectors | `sic_dimension_four` | `Sic_Dimension_Four` |
| For every d ≥ 2, the set of t in [−1/d, 1] with rank d² is closed and semialgebraic, hence a finite union of intervals and points | `closed_square_rank`, `square_rank_semialgebraic`, `square_rank_finite_intervals` | `Closed_Parameter_Set`, `Semialgebraic_Square_Rank` |
| On each side of t = 0, the rank is d² for all t near 0 or larger than d² for all t near 0 | `square_rank_near_zero` | `Semialgebraic_Square_Rank` |
| Limits of decompositions as t → 0 | `excluded_limits` | `Limit_Zero/Limits_Of_Decompositions` |
| Limits of decompositions as t → 1 | `limit_of_decompositions` | `Limit_At_One` |

### Powers of channels

| Result | Theorem | Theory |
|---|---|---|
| Criteria for two channels to have the same operator system | `same_operator_system_iff` | `Same_Operator_System` |
| If the operator systems of the first d² − 2 powers agree, then those of all powers agree | `finite_test_for_powers` | `Finite_Test` |
| The least number n(d) of powers that decides this satisfies ⌊(d − 2)²/4⌋ + 1 ≤ n(d) ≤ d² − 2 for d ≥ 4 | `number_of_powers_bounds` | `Number_Of_Powers` |
| n(2) = 2 and n(3) = 3 | `number_of_powers_two`, `number_of_powers_three` | `Number_Of_Powers`, `Dimension_Three/Number_Of_Powers_Three` |

### General theorems used or related

| Result | Theorem | Theory |
|---|---|---|
| Cahill, Mixon, and Strawn: the space of finite unit norm tight frames in ℂᵈ is path-connected | `unit_norm_tight_frames_path_connected` | `Unit_Norm_Frames` |
| The same for unit vectors x_k with any fixed sum Σ x_k x_k\* | `unit_vectors_with_sum_path_connected` | `Unit_Norm_Frames` |
| Tarski and Seidenberg: the projection of a semialgebraic set to a coordinate axis is semialgebraic | `projection_semialgebraic` | `Semialgebraic_Sets` |

## Definitions to read first

- `outer`, `rank_one_kraus`, `entanglement_breaking_rank`, and `depolarizing_map` (the map Φ_t) in `Entanglement_Breaking`
- `separable` and `entanglement_breaking` in `Separable_Outputs`
- `sic` in `Limit_At_One`
- `semialgebraic` in `Semialgebraic_Sets`
- `operator_system` in `Operator_Systems`, `power_system` in `Powers_Of_Channels`, and `number_of_powers` in `Number_Of_Powers`

The dimension d is the cardinality `CARD('d)` of a finite index type, so a d × d matrix has type `complex ^ 'd ^ 'd`.

## Foundations

The theories contain no `sorry` and no axioms beyond Isabelle/HOL, and the main results have no unproved assumptions.

## Build

The project needs Isabelle2026 and no AFP entries. In this directory, run

```
isabelle build -d . Entanglement_Breaking_Rank_Dimension_Three Entanglement_Breaking_Rank_Dimension_Five
```

| Session | Content |
|---|---|
| `Entanglement_Breaking_Rank` | the main results, on top of `HOL-Analysis` |
| `Entanglement_Breaking_Rank_Dimension_Three` | powers of channels for d = 3 |
| `Entanglement_Breaking_Rank_Limit_Zero` | limits of decompositions as t → 0 |
| `Entanglement_Breaking_Rank_Dimension_Five` | transitive decompositions for d = 5 |

## Paper

The directory `paper` contains the paper with the proofs in ordinary mathematical language (`paper.pdf`, `paper.tex`) and its programs (`anc`). The Isabelle icons in the paper are links to the corresponding theorems in this repository.

## Author

Dustin Bryant
