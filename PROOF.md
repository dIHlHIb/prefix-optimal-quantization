# A sharp isolation criterion for a finite prefix and a dyadic tail

## Setting and existence

At sites 1, 2, … let the first ℓ ≥ 1 weights be arbitrary positive numbers.
At site ℓ+1+i put w·2^(−i) for i ≥ 0, with w > 0. Choose n = ℓ+m distinct
ordered real centers, m ≥ 3. Minimize the sum of weight times squared
distance to a nearest center. The objective scales linearly with the weights.

An optimum exists. The distribution has finite second moment. Take a
minimizing sequence, clip centers below 1 to 1, and pass to a subsequence
in which each coordinate converges in [1,∞]. Clipping can only lower the
cost. For each site the minimum of the squared distances converges in
the extended reals. Fatou's lemma bounds the limiting cost by the infimum.
At least one center is finite. If discarding infinite or repeated centers
left fewer than n, we could add a center at a site with positive error and
fill any remaining slots, strictly beating the infimum.

Break ties to the left. Nearest-center cells are intervals, and an unused
center could be moved to improve the cost. Each occupied center must equal
its cell mean, since moving to the mean strictly improves any other choice
and nearest reassignment cannot raise the cost. Means of successive
nonempty intervals are strictly ordered. There can be no tied site in an
optimum. Reassigning that site alone would leave the optimal cost unchanged
but would empty a cell or change its required mean.

Consequently we may minimize over partitions into n nonempty consecutive
blocks, summing their costs at their means. Every such partition gives an
upper bound on the center optimum, and an optimal set of centers realizes
one of these partitions. At equality the partition itself is nearest,
since any strictly better assignment would improve the optimum.

## Direct proof for the permutation family

[Definition 1.2 and Conjecture 1.5 of Gomez et al.](https://arxiv.org/pdf/2305.02372v1#page=2)
use k ≥ 2 and n ≥ k+2. Place 2^(−1), …, 2^(−(k−1)) in any order at
sites 1 through k−1. The mass at j ≥ k is 2^(−j). We prove that every
optimum has its j-th center at j for 1 ≤ j ≤ n−3.

Use singletons through n−2, the pair n−1,n, and the remaining infinite
block. Their two nonzero costs are (2/3)2^(−n) and 2·2^(−n), by the
calculations below. This gives an upper bound U=(8/3)2^(−n).
For j≤n−3 the masses at j and j+1 are at least 8·2^(−n) and 4·2^(−n)
respectively. Indeed the smallest permuted mass is 2^(−(k−1)), and
k−1≤n−3. The same two bounds follow directly from the indices in the tail.

Two adjacent sites of masses p,q assigned to a common center cost at least
pq/(p+q). After translating the first to zero, completing the square gives

    p t² + q(1−t)² = pq/(p+q) + (p+q)(t−q/(p+q))².

The price increases in each mass, so any such pair with j≤n−3 already
costs at least U. Some other atom has positive error because infinitely
many sites remain. Hence no such pair shares a cell. The interval and
mean properties give the conjectured centers.

## Cost of a pure tail

Translate the first site to zero and use first weight 1. The zeroth,
first and second raw moments are 2, 2 and 6 respectively, by differentiating
the geometric series at 1/2. Thus one center costs T₁=6−2²/2=4.
For a finite block, subtract the square of its first moment divided by
its mass from its second moment. The first one, two, three and four
sites have respective costs 0, 1/3, 13/14 and 97/60.

For m≥2, a first block of length s leaves cost 2^(−s) T_(m−1) by
translation and scaling. Lengths at least four are excluded because
97/60 > 4/3, and a pair followed by the whole remaining tail costs
4/3 with two centers. More centers can only decrease the cost.
The three candidates for T_m are therefore

    T_(m−1)/2,    1/3 + T_(m−1)/4,    13/14 + T_(m−1)/8.

At m=2 length two wins with 4/3. At m=3 lengths one and two tie at
2/3. Afterwards T_(m−1)≤2/3, so length one alone wins. This proves
T_m=(16/3)2^(−m) for m≥2. For m≥3 there are exactly two optimal
partitions. Before the last infinite block their finite block lengths are

* m−2 singletons followed by a pair, or
* m−3 singletons followed by two pairs.

## Threshold proof for the general prefix

The least cost subject to isolating the entire prefix is D=w T_m.
An isolated partition pays at least this much on the tail. To attain it,
use the prefix sites as centers and either optimal tail partition. The
first tail center is at most 1/3 beyond the first tail site, so the
boundary lies strictly between the last prefix site and the first tail site.
Let H be the minimum pq/(p+q) over the ℓ adjacent pairs starting at
sites 1 through ℓ, including the boundary with the first tail site.
Call a pair joined if its two sites belong to the same cell.

**One merge gives necessity.** Joining just an internal prefix pair
and keeping all other prefix sites single frees a center for the tail.
The new tail optimum is w T_(m+1)=D/2. Joining the boundary pair
instead leaves m centers for a tail beginning at w/2, also costing D/2.
Taking a pair of price H gives a feasible partition of cost H+D/2.
If H<D/2 it beats isolation. At equality this partition ties isolation.

**A bound for any number of joins.** Appending the next atom of
weight q at position x to a block of mass M and mean μ increases its
minimum cost by Mq(x−μ)²/(M+q), by completing the square again.
Here x−μ≥1 and M is at least the weight of the preceding site. Thus
the block costs at least the sum of its internal adjacent prices. For
an infinite block the finite bounds pass to the limit by convergence
of the moments.

**Sufficiency and strictness.** Assume H≥D/2. Count only joins that
touch the prefix.

* Two or more cost at least D, with further positive cost from the
  infinitely many remaining increments in the last cell.
* One internal join leaves m+1 tail cells. The total is at least H+D/2.
* A boundary join alone, with one tail site absorbed, leaves m cells
  starting at weight w/2. This also costs at least H+D/2 in total.
  If more sites are absorbed, the next increment alone costs at least
  w/3 ≥ D/2 since m≥3. Add this to the boundary price.
* Zero such joins means the prefix is isolated.

Thus the minimum is D whenever H≥D/2. Every nonisolating partition
costs strictly more when H>D/2, and the tied construction above proves
both kinds occur at equality. These are optima for actual centers by
the equivalence with interval partitions.

In the permutation family ℓ=k−1, m=n−k+1 and w=2^(−k). All prefix
masses are at least 2w, so H≥2w/3>w/3≥D/2. The two tail partitions
give exactly the two optima of Theorem 1.3, now without its additional
center assumption. They start with at least m−3 singletons, giving
ℓ+m−3=n−3 fixed centers in all. With total mass one, V_n=D=(8/3)2^(−n),
so the quantization dimension lim 2 log n/(−log V_n) is zero.

## How the Lean induction works

The proof in [Threshold.lean](lean/Threshold.lean) removes one site at a
time from the left. Suppose a cell starts with masses p,q and contains
at least two sites. After removing p the remaining block has mass M ≥ q
and its mean lies at distance y ≥ 1 from the removed site. Completing
the square shows that the cost decreases by

    pM y²/(p+M) ≥ pq/(p+q).

This gives a short induction on the prefix length. When the first site
is a singleton, removing it leaves m unchanged. Otherwise the number
of cells stays the same and the remaining prefix is shorter by one.
The new tail parameter is m+1, so the isolation cost is D/2. Every
remaining price is at least H ≥ D/2 and in particular at least D/4.
The induction hypothesis therefore gives a lower bound of D/2 on the
remaining cost. Adding the removed price gives at least D, strictly
more when H > D/2. This accounts for every number of joins. The
construction at a minimum-price pair gives the other direction.

For a pure tail the same argument works by induction on the number
of cells and then on the first block length. At a join the removed
price is w/3 and the suffix still has m cells, now starting at w/2.
For m ≥ 3 this gives at least w/3 + D/2 ≥ D. For m ≥ 4 the price
alone is at least D and the suffix costs strictly more than zero.
The two-cell base case uses the checked short-block costs and the
fact that truncating a block cannot increase its minimized cost.

The formal existence proof also works when H < D/2. A first cell
containing four pure-tail sites already costs at least 97w/60, more
than the isolated construction. Hence only finitely many first cuts
need consideration. Minimize over their suffixes by induction on
the number of cells, using the pure-tail solution when the prefix runs out.

The infinite sum has a direct certificate in [Moments.lean](lean/Moments.lean).
At relative center x write R(w,x) = 4w + 2w(x−1)². Expanding gives
R(w,x) = wx² + R(w/2,x−1). The first two terms A of the series satisfy
A ≥ w/3 and A ≥ (w/2)(x−1)², hence R ≤ 16A. If a bound on all partial
sums fell short of R by a positive gap g, the same gap would remain
after removing two terms from both R and the bound. Each successive
pair would then consume at least g/16. The Archimedean property rules
this out. Thus R is the least upper bound of the partial sums.

For the nearest-center result, [Nearest.lean](lean/Nearest.lean)
allows arbitrary assignments on each finite prefix. With centers x < y
the first center is at least as close at a site a when 2a ≤ x+y.
Past the midpoint it can be discarded. Iterating this observation
gives consecutive cells at no extra cost and may skip unused centers.
Splitting off the first site of the infinite cell strictly improves
any solution using fewer than n centers. In the other direction,
the strictly ordered means of any partition realize its cost under
that assignment and hence give an upper bound for nearest assignment.
[Transfer.lean](lean/Transfer.lean) combines these directions.

## Checks

Run `bash check-lean.sh` for the formal proof and `bash check.sh` for the
independent finite tests. See the [README](README.md) for scope and setup.
