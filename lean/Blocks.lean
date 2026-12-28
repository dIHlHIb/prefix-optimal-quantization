import Arithmetic

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {a b c d : F}

theorem pricePos (pa : 0 < a) (pb : 0 < b) : 0 < price a b :=
  divPos (prodPos pa pb) (sumPos pa pb)
theorem priceComm (a b : F) : price a b = price b a := by
  rw [price, price, ac, mc]
theorem priceLe (pa : 0 < a) (pb : 0 < b) (h : b ≤ c) : price a b ≤ price a c := by
  have pc := ltr pb h
  have h₁ := sumPos pa pb
  have h₂ := sumPos pa pc
  have m := plusL (times (prodPos pa pa) h) (a*b*c)
  have t : (a+c)*(a*b) ≤ (a+b)*(a*c) := by
    simp only [rd, dist, ma, mc, mlc] at m ⊢
    exact m
  rcases weak.mp t with l | e
  · apply we
    apply (mulLt h₂).mp
    apply (mulLt h₁).mp
    unfold price
    rw [mlc, mc (a+b) (_ / _), divMul _ h₁, mc (a+c) (_ / _), divMul _ h₂]
    exact l
  · apply weak.mpr; right
    apply cancelMul h₂
    apply cancelMul h₁
    unfold price
    rw [mlc, mc (a+b) (_ / _), divMul _ h₁, mc (a+c) (_ / _), divMul _ h₂]
    exact e
theorem priceMono (pa : 0 < a) (pb : 0 < b) (h : a ≤ c) (g : b ≤ d) :
    price a b ≤ price c d := by
  rw [priceComm a, priceComm c]
  apply chain (priceLe pb pa h)
  rw [priceComm b, priceComm d]
  exact priceLe (ltr pa h) pb g

theorem subAdd (a b : F) : (a + -b) + b = a := by rw [aa, na, az]
theorem subZero (a b : F) : a + -b = 0 ↔ a = b := by
  constructor
  · intro h
    have := subAdd a b
    rwa [h, za, eq_comm] at this
  · intro h; rw [h, an]
theorem balance (x y : F) :
    sq (x + -y) + (x*y + x*y) = sq x + sq y := by
  suffices ∀ z : F, sq z + ((z+y)*y + (z+y)*y) = sq (z+y) + sq y by
    have := this (x + -y)
    rwa [subAdd] at this
  intro z
  simp only [sq, rd, dist, aa, ac, alc, mc]

/-- Weighted square identity. No restriction on the center x or distance y. -/
theorem square (pa : 0 < a) (pb : 0 < b) (x y : F) :
    price a b * sq y + (a+b) * sq (x + -(b*y/(a+b))) =
    a * sq x + b * sq (x + -y) := by
  let z := b*y/(a+b)
  have pm := sumPos pa pb
  have mean : (a+b)*z = b*y := by rw [mc]; exact divMul _ pm
  have pr : (a+b)*price a b = a*b := by rw [mc]; exact divMul _ pm
  have cross : (a+b)*(x*z+x*z) = b*(x*y+x*y) := by
    rw [dist, mlc (a+b) x, mean, dist, mlc b x]
  have con : (a+b)*sq z + price a b * sq y = b * sq y := by
    apply cancelMul pm
    rw [dist, sq, ← ma (a+b) z, mean, mlc (a+b) (b*y), mean, ← ma (a+b) (price a b), pr]
    simp only [sq, rd, dist, ma, mc, mlc, ac]
  apply cancelAdd (a := b*(x*y+x*y))
  change _ + (_ + (a+b) * sq (x + -z)) = _
  rw [alc, ← cross, ← dist (a+b) (x*z+x*z), ac (x*z+x*z), balance,
      dist (a+b), alc (price a b * sq y), ac (price a b * sq y), con, rd,
      cross, alc (b*(x*y+x*y)), ← dist b (x*y+x*y), ac (x*y+x*y), balance, dist, aa]

theorem putSquare {p : F} {u : Block F} (pp : 0 < p) (pm : 0 < u.mass) (x : F) :
    atCenter (put p u) x = p * sq x + atCenter u (x + -1) := by
  have e : -(1 + u.mean) = -1 + -u.mean := by
    apply cancelAdd (a := 1 + u.mean)
    rw [an, aa, alc u.mean, an, az, an]
  -- The new center relative to the old mean is x - (1 + u.mean).
  simp only [atCenter, put]
  rw [aa, alc (price p u.mass * _), square pp pm, e, aa x]
  simp only [aa, ac, alc]

theorem atLeast {u : Block F} (h : 0 < u.mass) (x : F) : u.err ≤ atCenter u x :=
  rise _ (nn (we h) (sqNN _))
theorem atMean {u : Block F} (h : 0 < u.mass) (x : F) :
    atCenter u x = u.err ↔ x = u.mean := by
  constructor
  · intro e
    by_cases k : x = u.mean
    · exact k
    have := inc u.err (prodPos h (sqPos (fun l => k ((subZero _ _).mp l))))
    exact (irr _ (e ▸ (show u.err < atCenter u x from this))).elim
  · intro e
    rw [atCenter, e, an, sq, mz, mz, az]

theorem headPos {s : Law F} (h : s.Positive) : 0 < head s := by
  obtain ⟨_|⟨p,ps⟩,w⟩ := s
  · exact h.2
  · exact h.1 p (by simp)
theorem nextPos {s : Law F} (h : s.Positive) : (next s).Positive := by
  obtain ⟨_|⟨p,ps⟩,w⟩ := s
  · exact ⟨h.1, hp h.2⟩
  · exact ⟨fun q m => h.1 q (List.mem_cons_of_mem _ m), h.2⟩
theorem skipPos {s : Law F} (h : s.Positive) (k : Nat) : (skip s k).Positive := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih (nextPos h)

def Good (u : Block F) := 0 < u.mass ∧ 0 ≤ u.mean ∧ 0 ≤ u.err
theorem putGood {p : F} {u : Block F} (pp : 0 < p) (g : Good u) :
    Good (put p u) ∧ 0 < (put p u).err := by
  have y := ltr pos (rise _ g.2.1)
  have m := sumPos pp g.1
  have e := ltr (prodPos (pricePos pp g.1) (prodPos y y)) (rise _ g.2.2)
  exact ⟨⟨m, we (divPos (prodPos g.1 y) m), we e⟩, e⟩
theorem frontGood {s : Law F} (h : s.Positive) (k : Nat) :
    Good (front s k) ∧ head s ≤ (front s k).mass := by
  induction k generalizing s with
  | zero => exact ⟨⟨headPos h, refl _, refl _⟩, refl _⟩
  | succ k ih =>
    have g := (ih (nextPos h)).1
    exact ⟨(putGood (headPos h) g).1, we (inc _ g.1)⟩
theorem lastGood {s : Law F} (h : s.Positive) :
    Good (last s.w s.ps) ∧ 0 < (last s.w s.ps).err := by
  obtain ⟨ps,w⟩ := s
  induction ps with
  | nil =>
    have e := prodPos h.2 (np (i := 4) (by decide))
    exact ⟨⟨prodPos h.2 (np (by decide)), we pos, we e⟩, e⟩
  | cons p ps ih => exact putGood (headPos h) (ih (nextPos h)).1

theorem lossPos {s : Law F} (h : s.Positive) (c : Cuts) : 0 < loss s c := by
  induction c generalizing s with
  | nil => exact (lastGood h).2
  | cons k c ih =>
    rw [loss, ac]; exact ltr (ih (skipPos h _)) (rise _ (frontGood h k).1.2.2)

theorem peel (s : Law F) (c : Cuts) : loss s (0::c) = loss (next s) c := za _

/-- Removing the first atom of a joined cell still leaves a nonempty cell.
The price is a lower bound on the decrease, even for a very long first cell. -/
theorem join {s : Law F} (h : s.Positive) (k : Nat) (c : Cuts) :
    price (head s) (head (next s)) + loss (next s) (k::c) ≤ loss s ((k+1)::c) := by
  have g := frontGood (nextPos h) k
  have y := rise 1 g.1.2.1
  have z : 1 ≤ sq (1 + (front (next s) k).mean) := by
    have := times (ltr pos y) y
    rw [mo] at this
    exact chain y this
  have t := times (pricePos (headPos h) g.1.1) z
  rw [mo] at t
  rw [loss, loss, ← aa, front]
  exact plusL (plusL (chain (priceLe (headPos h) (headPos (nextPos h)) g.2) t) _) _

theorem pairCost (s : Law F) : (front s 1).err = price (head s) (head (next s)) := by
  simp only [front, put, single, sq, az, mo]

end Prefix
