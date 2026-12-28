# When must an optimal scalar quantizer isolate the prefix?

**Author** dIHlHIb · **License** MIT

**AI-generated. No human has reviewed this work.** This includes the proofs,
programs, Lean files and publication checks.

## Problem

Place positive weights at the consecutive integer sites 1, 2, … . The first
ℓ ≥ 1 weights may be arbitrary. Starting at site ℓ+1 they are w, w/2, w/4, …
with w > 0. Choose n distinct real centers to minimize the sum of each weight
times the squared distance to its closest center. We use **unnormalized cost**.
Divide by total mass to obtain an expectation.

A cell consists of the sites assigned to one center. Isolating the prefix
means that each of the first ℓ sites has a cell to itself.

## Exact threshold

Fix n = ℓ + m, m ≥ 3. Put D = (16w/3) 2^(−m), the best cost subject to
prefix isolation. For neighboring weights p and q the smallest cost of
putting those two sites together is pq/(p+q). Let H be the minimum of
these prices over the ℓ pairs starting at sites 1 through ℓ, including
the pair across the boundary.

| Condition | Optima that isolate the whole prefix | Minimum cost |
| --- | --- | --- |
| H > D/2 | All | D |
| H = D/2 | Some, with other optima that merge a pair | D |
| H < D/2 | None | Less than D |

For any fixed positive prefix, every optimum eventually isolates it.
The strict test is `2^m > 8w/(3H)` for m ≥ 3.

## Consequence for the original conjecture

[Conjecture 1.5 of Gomez et al.](https://arxiv.org/pdf/2305.02372v1#page=2)
concerns k ≥ 2, n ≥ k+2 and the masses 2^(−1), …, 2^(−(k−1)) in any order,
then 2^(−j) at every site j ≥ k. Every optimum has its j-th smallest
center at j for 1 ≤ j ≤ n−3. This proves the conjecture for the stated
permutation family and supplies the missing center hypothesis of Theorem 1.3.

Indeed, ℓ = k−1, m = n−k+1, w = 2^(−k) and H ≥ 2w/3 > w/3 ≥ D/2.
All optima isolate the prefix. Both optimal tail partitions begin with
at least m−3 singletons, giving the remaining fixed centers. Total mass
is one and the minimum distortion is V_n = (8/3) 2^(−n).
The [proof](PROOF.md) also gives a short direct argument.

## Reproduce the checks

Use Bash, cmp and Python 3.10 or later. From the repository root run

```sh
bash check.sh
```

* `code/dp.py` optimizes over the first cut recursively and evaluates the
  infinite last cell by its moments.
* `code/masks.py` uses pairwise distances, masks for the prefix cuts and
  a separate tail recurrence. It compares the cost and two counts with the
  first program. These summaries do not identify individual partitions.
* `code/audit.py` enumerates complete cut sequences with cost pruning and
  checks each reference row. It also tries nonunit tail weights and
  simultaneous ties.

For w = 1 and each m in {3,4,5}, the tests use all permutations of
2, 4, …, 2^ℓ for 1 ≤ ℓ ≤ 5 and every prefix of length 1 to 3 over
{1/8, 1/4, 1/2, 1, 2}. The grids contribute 459 and 465 rows.
The prefix (2,) occurs in both for each m. This gives 924 rows, 921
distinct settings and 47 equality cases.

The generated `code/dp.txt` must match `data/dp.txt`. Each row gives the
prefix tuple, m, minimum cost, number of optimal partitions and number
isolating the prefix. All calculations use exact fractions.
See `data/check_output.txt` for the run.

## Lean 4.19.0

With plain Lean 4.19.0 on `PATH`, run the full formal check from the repository root.

```sh
bash check-lean.sh
```

This rebuilds every module in order with one worker, treats warnings as errors,
and prints the axiom dependencies. It writes compiled files to `.lean-build/`.
The checked output is in [data/lean_output.txt](data/lean_output.txt).
Only standard Lean axioms occur (`propext`, `Classical.choice`, `Quot.sound`).
The Python tests above are independent of the Lean proof.

### Formal statements

Start at [Statement.lean](lean/Statement.lean) for the definitions of
`ExactThreshold` and `Conjecture15`, and [Nearest.lean](lean/Nearest.lean)
for the unrestricted objective. All theorem names below are in `Prefix`.

* [exactThreshold](lean/Threshold.lean) proves the entire table for every
  positive prefix and tail weight, including the existence of minimizers
  in all three cases. A list of natural numbers encodes all finite lengths
  minus one. The remaining cell always extends to infinity. The minimum
  defining H includes the boundary pair.
* [thresholdAndCenters](lean/Results.lean) supplies H and proves the
  correspondence with strictly increasing tuples of distinct centers.
  Every optimal partition has such a realization. Every optimal tuple
  attains the same cost on an optimal partition into exactly n cells.
* [nearestConjecture15](lean/Transfer.lean) proves existence and the first
  n−3 fixed centers for every optimal tuple, with the weights specified
  by `List.Perm`. The proof applies the strict row and then the
  [forced tail singletons](lean/Tail.lean).
* [finiteExact, moments and lastExact](lean/Moments.lean) verify the
  squared-error sums. The infinite cost is the least upper bound of
  the partial sums. The translated tail has raw moments 2w, 2w, 6w.
  [square and putSquare](lean/Blocks.lean) verify the mean calculation
  at an arbitrary center.

The algebra uses the explicit ordered-field laws in `Scalar`. The
infinite-sum interpretation and the nearest-center reduction also use
the Archimedean property. [Rationals.lean](lean/Rationals.lean) constructs
the rationals from integer fractions and proves both interfaces.
`rationalThresholdAndCenters` and `rationalNearest` have no field or
analysis assumptions left. The real-number reading specializes the
general theorems to the usual Archimedean ordered field of reals.
The repository does not construct the real numbers.

`Within` bounds every finite prefix cost, allowing an independent choice
of center at each site. For a finite tuple this is equivalent to bounding
the sum of the nearest squared distances, since the finite choices can
all be minimized separately. The [interval reduction](lean/Voronoi.lean)
proves a cut exists at each midpoint and allows unused centers. Strict
improvement by splitting the last cell rules them out at optimality.

[PROOF.md](PROOF.md) explains the mathematics and the shorter induction
used in Lean. The classification of both optimal tail shapes, the
normalization to a probability distribution and the dimension limit
are left in prose. The earlier [Distortion.lean](lean/Distortion.lean)
integer checks are retained separately.

## Related work

[Gomez et al.](https://arxiv.org/abs/2305.02372) prove Theorem 1.3 under a
center assumption and discuss the open case in Remark 5.3. For the pure
dyadic distribution, Cabasag et al., *Optimal quantization for nonuniform
discrete distributions*, §4, already give the optimal sets and costs, as
reported in [Tamrakar et al., §6, reference 16](https://arxiv.org/abs/2507.07923).
The latter paper studies geometric constraints. The contribution here is
the prefix criterion, including equality, and the proof for arbitrary
permutations in Conjecture 1.5. We make no general priority claim.
