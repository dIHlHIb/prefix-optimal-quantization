import Blocks

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {a b c d : F}

def tail (w : F) : Law F := ⟨[],w⟩
theorem tailPos (h : 0 < a) : (tail a).Positive := ⟨by simp [tail], h⟩

/-- Truncating a finite block can only decrease its minimized loss.
Compare both assigned costs at the *longer* block's mean. -/
theorem truncate {s : Law F} (h : s.Positive) {i j : Nat} (le : i ≤ j) :
    (front s i).err ≤ (front s j).err := by
  have aux : ∀ (t : Law F), t.Positive → ∀ i j : Nat, i ≤ j → ∀ x : F,
      atCenter (front t i) x ≤ atCenter (front t j) x := by
    intro t ht k
    induction k generalizing t with
    | zero =>
      intro j hj x
      cases j with
      | zero => exact refl _
      | succ j =>
        have g := (frontGood (nextPos ht) j).1
        rw [front, front, putSquare (headPos ht) g.1, atCenter, single]
        simp only [show -(0:F) = 0 by have e := na (0:F); rwa [az] at e, az, za]
        exact rise _ (chain g.2.2 (atLeast g.1 _))
    | succ i ih =>
      intro j hj x
      cases j with
      | zero => omega
      | succ j =>
        rw [front, front, putSquare (headPos ht) (frontGood (nextPos ht) i).1.1,
          putSquare (headPos ht) (frontGood (nextPos ht) j).1.1]
        exact plusR _ (ih _ (nextPos ht) j (by omega) _)
  have g := (frontGood h j).1
  have t := aux s h i j le (front s j).mean
  rw [(atMean g.1 _).mpr rfl] at t
  exact chain (atLeast (frontGood h i).1.1 _) t

/-- Ratios for mass, mean and cost relative to the first weight
(the mean is in site coordinates). -/
def row (w : F) (i j k l r u : Nat) : Block F :=
  ⟨w * frac i j, frac k l, w * frac r u⟩

/-- One checked row of the short-block calculation. -/
theorem extend {w : F} (h : 0 < w) (i j k l r u I J K L R U v z : Nat)
    (pi : 0 < i) (pj : 0 < j)
    (hm : 1 + frac 1 2 * frac i j = (frac I J : F))
    (hc : frac 1 2 * frac i j * (1 + frac k l) = (frac K L : F) * frac I J)
    (hp' : frac 1 2 * frac i j = (frac v z : F) * frac I J)
    (he : frac v z * sq (1 + frac k l) + frac 1 2 * frac r u = (frac R U : F)) :
    put w (row (half w) i j k l r u) = row w I J K L R U := by
  let q := half w * frac i j
  have pq : 0 < q := prodPos (hp h) (fp pi pj)
  have mass : w + q = w * frac I J := by
    rw [← hm, dist, mo, ← ma]; rfl
  have center : q * (1 + frac k l) / (w + q) = frac K L := by
    apply (clearDiv (sumPos h pq)).mpr
    rw [mass, mlc (frac K L), ← hc]
    simp only [q, half, ma]
  have pr : price w q = w * frac v z := by
    apply (clearDiv (sumPos h pq)).mpr
    rw [mass, ma, mlc (frac v z), ← hp']
    simp only [q, half, ma]
  change Block.mk (w + q) _ (price w q * _ + _) = _
  rw [mass, pr]
  unfold row
  congr 1
  · change (w * frac v z) * sq (1 + frac k l) + half w * frac r u = _
    rw [half, ma, ma, ← dist, he]

theorem oneSite (w : F) : front (tail w) 0 = row w 1 1 0 1 0 1 := by
  rw [row, f1, f0, mo, mz]; rfl

macro "row_check" : tactic =>
  `(tactic| (first | decide | (simp (disch := decide) only [sq, ← f1, fm, fa] <;> apply feq <;> decide)))

theorem twoSites {w : F} (h : 0 < w) : front (tail w) 1 = row w 3 2 1 3 1 3 := by
  change put w (front (tail (half w)) 0) = _
  rw [oneSite]
  apply extend h 1 1 0 1 0 1 3 2 1 3 1 3 1 3 <;> row_check

theorem threeSites {w : F} (h : 0 < w) : front (tail w) 2 = row w 7 4 4 7 13 14 := by
  change put w (front (tail (half w)) 1) = _
  rw [twoSites (hp h)]
  apply extend h 3 2 1 3 1 3 7 4 4 7 13 14 3 7 <;> row_check

theorem fourSites {w : F} (h : 0 < w) : front (tail w) 3 = row w 15 8 11 15 97 60 := by
  change put w (front (tail (half w)) 2) = _
  rw [threeSites (hp h)]
  apply extend h 7 4 4 7 13 14 15 8 11 15 97 60 7 15 <;> row_check

theorem tailPrice {w : F} (h : 0 < w) : price w (half w) = w * frac 1 3 := by
  have e := pairCost (tail w)
  rw [twoSites h] at e
  exact e.symm

theorem twoHit {w : F} (h : 0 < w) : loss (tail w) [1] = D w 2 := by
  rw [loss, twoSites h, Dtwo]
  change w * frac 1 3 + half (half w) * N 4 = _
  simp only [intFrac 4, half, ma, ← dist]
  congr 1
  fractions

theorem twoLower {w : F} (h : 0 < w) (k : Nat) : D w 2 ≤ loss (tail w) [k] := by
  match k with
  | 0 =>
    rw [peel, Dtwo]
    change _ ≤ half w * N 4
    rw [half, ma, intFrac, fm _ _ _ _ (by decide) (by decide)]
    exact we ((mulLt h).mpr (flt (by decide) (by decide) (by decide)))
  | 1 => rw [twoHit h]; exact refl _
  | 2 =>
    rw [loss, threeSites h, Dtwo]
    change _ ≤ w * frac 13 14 + half (half (half w)) * N 4
    simp (disch := decide) only [intFrac 4, half, ma, ← dist, fm, fa]
    exact we ((mulLt h).mpr (flt (by decide) (by decide) (by decide)))
  | k+3 =>
    rw [loss]
    apply chain _ (we (inc _ (lossPos (skipPos (tailPos h) _) _)))
    apply chain _ (truncate (tailPos h) (show 3 ≤ k+3 by omega))
    rw [fourSites h, Dtwo, row]
    exact we ((mulLt h).mpr (flt (by decide) (by decide) (by decide)))

end Prefix
