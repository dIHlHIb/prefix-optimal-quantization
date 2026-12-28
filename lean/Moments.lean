import Short

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {a b c d : F}

/-- Archimedean property, used only to identify the infinite sum.
For nonnegative summands the sum is the least upper bound of partial sums. -/
def Archimedean (F : Type) [Scalar F] : Prop :=
  ∀ x y : F, 0 < x → ∃ n : Nat, y < N n * x

def IsSum (p : Nat → F) (v : F) : Prop :=
  (∀ n, p n ≤ v) ∧ ∀ u, (∀ n, p n ≤ u) → v ≤ u

def finiteCost (s : Law F) (x : F) : Nat → F
  | 0 => head s * sq x
  | k+1 => head s * sq x + finiteCost (next s) (x + -1) k

theorem finiteExact {s : Law F} (h : s.Positive) (x : F) (k : Nat) :
    atCenter (front s k) x = finiteCost s x k := by
  induction k generalizing s x with
  | zero =>
    have z : -(0:F) = 0 := by have e := na (0:F); rwa [az] at e
    simp only [atCenter, front, single, z, az, za, finiteCost]
  | succ k ih =>
    rw [front, putSquare (headPos h) (frontGood (nextPos h) k).1.1,
      finiteCost, ih (nextPos h)]

/-- Pure dyadic tail, center relative to its first site. -/
def total (w x : F) := atCenter (last w []) x

/-- Raw moment certificate. Add the cross term to display the three
coefficients (mass, first moment and second moment) without subtraction. -/
theorem moments (w x : F) :
    total w x + (w*N 2)*(x+x) = (w*N 2)*sq x + w*N 6 := by
  have b := balance x 1
  rw [mo, show sq (1:F) = 1 from mo _] at b
  change w * N 4 + (w*N 2)*sq (x + -1) + _ = _
  rw [aa, ← dist, b, dist, mo]
  simp only [N, dist, mz, mo, za, az, aa, ac, alc]

private theorem para (x : F) :
    sq x + sq (x + -1 + -1) = sq (x + -1) + sq (x + -1) + (1+1) := by
  suffices ∀ t : F, sq (t+1) + sq (t + -1) = sq t + sq t + (1+1) by
    have e := this (x + -1)
    rwa [subAdd] at e
  intro t
  have e := balance t 1
  rw [mo, show sq (1:F) = 1 from mo _] at e
  rw [show sq (t+1) = sq t + 1 + (t+t) by
    simp only [sq, rd, dist, mo, om, aa, ac, alc], aa, ac (t+t), e]
  simp only [aa, ac, alc]

theorem unroll (w x : F) :
    total w x = w * sq x + total (half w) (x + -1) := by
  have h2 : half w * N 2 = w := by
    rw [half, ma, intFrac 2, show (frac 1 2 : F) * frac 2 1 = 1 by rw [← f1]; fractions, mo]
  have h4 : half w * N 4 = w * N 2 := by
    rw [show 4 = 2*2 from rfl, nmul, ← ma, h2]
  change w * N 4 + (w*N 2) * sq (x + -1) =
    w * sq x + (half w * N 4 + (half w * N 2) * sq (x + -1 + -1))
  rw [h4, h2, alc (w * sq x), ← dist w (sq x), para]
  simp only [N, za, rd, dist, mo, om, aa, ac, alc]

def two (w x : F) := w * sq x + half w * sq (x + -1)

/-- The first two summands control the entire remainder uniformly in x. -/
theorem control {w : F} (h : 0 < w) (x : F) : total w x ≤ two w x * N 16 := by
  have low : w * frac 1 3 ≤ two w x := by
    have e := atLeast (frontGood (tailPos h) 1).1.1 x
    rw [finiteExact (tailPos h), twoSites h] at e
    exact e
  have t : half w * sq (x + -1) ≤ two w x := by
    rw [two, ac (w*sq x)]
    exact rise _ (nn (we h) (sqNN _))
  have u := timesR (np (i := 12) (by decide)) low
  have v := timesR (np (i := 4) (by decide)) t
  have e : (frac 1 3 : F) * N 12 = N 4 := by rw [intFrac 12, intFrac 4]; fractions
  have f : (frac 1 2 : F) * N 4 = N 2 := by rw [intFrac 4, intFrac 2]; fractions
  rw [ma, e] at u
  rw [half, ma, mc (sq _), ← ma (w * frac 1 2), ma w (frac 1 2), f] at v
  have r := plus u v
  rw [← dist, ← nadd] at r
  exact r

/-- First n summands of the pure tail, with no approximation. -/
def partialTail (w x : F) : Nat → F
  | 0 => 0
  | n+1 => w * sq x + partialTail (half w) (x + -1) n

theorem tailSum (arch : Archimedean F) {w : F} (h : 0 < w) (x : F) :
    IsSum (partialTail w x) (total w x) := by
  constructor
  · intro n
    induction n generalizing w x with
    | zero =>
      have g := lastGood (tailPos h)
      exact chain g.1.2.2 (atLeast g.1.1 _)
    | succ n ih =>
      rw [partialTail, unroll]
      exact plusR _ (ih (hp h) _)
  intro u top
  apply flip
  intro less
  let gap := total w x + -u
  have gp : 0 < gap := by
    have t := (addLt (-u)).mpr less
    rw [na, ac] at t
    exact t
  let step := gap / N 16
  have ns : (0:F) < N 16 := np (by decide)
  obtain ⟨n,big⟩ := arch step u (divPos gp ns)
  suffices ∀ (v y b : F), 0 < v → (∀ j, partialTail v y j ≤ b) →
      total v y = b + gap → N n * step ≤ b by
    exact irr _ (ltr big (this w x u h top (shift _ _).symm))
  clear big
  induction n with
  | zero =>
    intro v y b _ bound _
    rw [N, zm]
    exact bound 0
  | succ n ih =>
    intro v y b pv bound eq
    let A := two v y
    have small : step ≤ A := by
      have q : gap ≤ b + gap := by
        rw [ac]; exact rise _ (bound 0)
      rw [← eq] at q
      have r := chain q (control pv y)
      apply flip
      intro l
      have m := (mulLt ns).mpr l
      rw [mc, mc (N 16), divMul _ ns] at m
      exact irr _ (ltr m r)
    have lower : N n * step ≤ b + -A := by
      apply ih (half (half v)) (y + -1 + -1) _ (hp (hp pv))
      · intro j
        have t := bound (j+2)
        rw [partialTail, partialTail, ← aa] at t
        have e := plusR (-A) t
        change -A + (A + _) ≤ _ at e
        rwa [← aa, na, za, ac (-A)] at e
      · rw [unroll, unroll (half v), ← aa] at eq
        apply cancelAdd (a := A)
        rw [← aa A (b + -A), shift]
        exact eq
    have t := plus lower small
    rw [subAdd] at t
    rw [N, rd, om]
    exact t

/-- Sum all the remaining exceptional weights and then n pure-tail atoms. -/
def partialLast (w x : F) (n : Nat) : List F → F
  | [] => partialTail w x n
  | p::ps => p * sq x + partialLast w (x + -1) n ps

theorem lastExact (arch : Archimedean F) {s : Law F} (h : s.Positive) (x : F) :
    IsSum (fun n => partialLast s.w x n s.ps) (atCenter (last s.w s.ps) x) := by
  obtain ⟨ps,w⟩ := s
  induction ps generalizing x with
  | nil => exact tailSum arch h.2 x
  | cons p ps ih =>
    have t := ih (x + -1) (nextPos h)
    change IsSum (fun n => p * sq x + partialLast w (x + -1) n ps)
      (atCenter (put p (last w ps)) x)
    rw [putSquare (p:=p) (u:=last w ps) (headPos h) (lastGood (nextPos h)).1.1]
    refine ⟨fun n => plusR _ (t.1 n),fun u b => ?_⟩
    have r := t.2 (u + -(p * sq x)) (fun n => by
      have l := plusR (-(p*sq x)) (b n)
      rwa [← aa, na, za, ac (-(p*sq x))] at l)
    have z := plusR (p*sq x) r
    rwa [shift] at z

#print axioms finiteExact
#print axioms moments
#print axioms lastExact
end Prefix
