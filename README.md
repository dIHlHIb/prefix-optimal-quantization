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

```sh
lean -j1 lean/Distortion.lean
```

The file uses plain Lean. It clears denominators to prove the two-site
square identity, equality at the mean and strictness away from it.
For positive rational weights one may first multiply by a common denominator.
It also verifies the scaled tail recurrence step and its ties, the halving
identity, the comparison of a single merge with isolation, and the strict
price bound for the permutation family. The reported dependencies in
`data/lean_output.txt` are standard Lean axioms (`propext`, `Quot.sound`,
`Classical.choice`).

The [proof in prose](PROOF.md) handles real centers, existence, the infinite
moments, the derivation of the block prices, and the argument covering all
partitions. The finite tests and Lean arithmetic cover parts of that proof.

## Related work

[Gomez et al.](https://arxiv.org/abs/2305.02372) prove Theorem 1.3 under a
center assumption and discuss the open case in Remark 5.3. For the pure
dyadic distribution, Cabasag et al., *Optimal quantization for nonuniform
discrete distributions*, §4, already give the optimal sets and costs, as
reported in [Tamrakar et al., §6, reference 16](https://arxiv.org/abs/2507.07923).
The latter paper studies geometric constraints. The contribution here is
the prefix criterion, including equality, and the proof for arbitrary
permutations in Conjecture 1.5. We make no general priority claim.
