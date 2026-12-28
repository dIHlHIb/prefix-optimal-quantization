import Moments
import Centers

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {s : Law F} {a b p q x y : F} {xs ys : List F}

def atom (s : Law F) (a x : F) := head s * sq (x + -a)

/-- The first j sites can be assigned independently to the listed centers
within budget b. Centers may be reused, skipped, or used out of order. -/
def Can (s : Law F) (a : F) (xs : List F) (b : F) : Nat → Prop
  | 0 => 0 ≤ b
  | j+1 => ∃ x ∈ xs, Can (next s) (a+1) xs (b + -atom s a x) j

/-- Upper bound on the infinite nearest-center cost. Each finite sum
of pointwise minima is at most b iff the corresponding Can holds. -/
def Within (s : Law F) (a : F) (xs : List F) (b : F) := ∀ j, Can s a xs b j

/-- Ordered tuples of distinct centers, minimizing over every possible
finite-prefix budget. This definition has no interval or occupancy premise. -/
def BestCenters (s : Law F) (n : Nat) (xs : List F) (v : F) :=
  xs.length = n ∧ xs.Pairwise (· < ·) ∧ Within s 1 xs v ∧
  ∀ ys : List F, ys.length = n → ys.Pairwise (· < ·) → ∀ u, Within s 1 ys u → v ≤ u

def NearestConjecture15 (F : Type) [Scalar F] : Prop :=
  ∀ (k n : Nat) (ps : List F), 2 ≤ k → k+2 ≤ n → ps.Perm (permuted k) →
    let s : Law F := ⟨ps, dyad 1 k⟩
    (∃ xs v, BestCenters s n xs v) ∧
    ∀ xs v, BestCenters s n xs v → Fixed 1 (n-3) xs

theorem move : p + q ≤ b ↔ q ≤ b + -p := by
  constructor
  · intro h
    have t := plusL h (-p)
    rwa [ac p, aa, an, az] at t
  · intro h
    have t := plusR p h
    rwa [shift] at t

theorem negLe (h : p ≤ q) : -q ≤ -p := by
  have t := plusL h (-q)
  rw [an] at t
  have r := move.mp t
  rwa [za] at r

theorem offset (a x : F) : x + -(a+1) = x + -a + -1 := by
  have t : -(a+1) = -a + -1 := by
    apply cancelAdd (a := a+1)
    rw [an, aa, alc 1, an, az, an]
  rw [t, aa]

theorem canMono {j : Nat} (h : Can s a xs p j) (le : p ≤ q) : Can s a xs q j := by
  induction j generalizing s a p q with
  | zero => exact chain h le
  | succ j ih =>
    obtain ⟨z,m,t⟩ := h
    exact ⟨z,m,ih t (plusL le _)⟩

theorem withinSub (h : Within s a xs b) (g : ∀ z ∈ xs, z ∈ ys) : Within s a ys b := by
  intro j
  have t := h j
  clear h
  induction j generalizing s a b with
  | zero => exact t
  | succ j ih =>
    obtain ⟨z,m,r⟩ := t
    exact ⟨z,g z m,ih r⟩

theorem consume (h : Within s a xs b) (low : ∀ z ∈ xs, atom s a x ≤ atom s a z) :
    Within (next s) (a+1) xs (b + -atom s a x) := by
  intro j
  obtain ⟨z,m,r⟩ := h (j+1)
  exact canMono r (plusR _ (negLe (low z m)))

theorem pay (h : Within (next s) (a+1) xs b) (m : x ∈ xs) (hs : s.Positive) :
    Within s a xs (atom s a x + b) := by
  intro j
  cases j with
  | zero =>
    have g : 0 ≤ atom s a x := nn (we (headPos hs)) (sqNN _)
    exact chain g (rise _ (h 0))
  | succ j =>
    exact ⟨x,m,canMono (h j) (move.mp (refl _))⟩

theorem singleWithin (arch : Archimedean F) (hs : s.Positive) (x a b : F) :
    Within s a [x] b ↔ atCenter (last s.w s.ps) (x + -a) ≤ b := by
  obtain ⟨ps,w⟩ := s
  induction ps generalizing a b with
  | nil =>
    have e (j : Nat) (u t r : F) :
        Can (tail u) t [x] r j ↔ partialTail u (x + -t) j ≤ r := by
      induction j generalizing u t r with
      | zero => exact Iff.rfl
      | succ j ih =>
        rw [partialTail, move, ← offset, ← ih, Can]
        simp [tail, next, atom, head]
    have t := tailSum arch hs.2 (x + -a)
    exact ⟨fun h => t.2 _ (fun n => (e n w a b).mp (h n)),
      fun g n => (e n w a b).mpr (chain (t.1 n) g)⟩
  | cons p ps ih =>
    have g := ih (a+1) (b + -atom ⟨p::ps,w⟩ a x) (nextPos hs)
    rw [offset] at g
    change _ ↔ atCenter (put p (last w ps)) (x + -a) ≤ b
    rw [putSquare (p:=p) (u:=last w ps) (headPos hs) (lastGood (nextPos hs)).1.1, move]
    constructor
    · intro h
      exact g.mp (consume h (by simp [refl]))
    · intro h j
      have m := pay (g.mpr h) (List.mem_singleton.mpr rfl) hs
      rw [shift] at m
      exact m j

/-- A finite first run, possibly empty. -/
def piece (s : Law F) (a x : F) : Nat → F
  | 0 => 0
  | k+1 => atom s a x + piece (next s) (a+1) x k

theorem pieceExact (hs : s.Positive) (a x : F) (k : Nat) :
    piece s a x (k+1) = atCenter (front s k) (x + -a) := by
  rw [finiteExact hs]
  induction k generalizing s a with
  | zero => rw [piece,piece,az]; rfl
  | succ k ih =>
    rw [piece,ih (nextPos hs),offset]; rfl

theorem payRun (hs : s.Positive) (m : x ∈ xs) (k : Nat)
    (h : Within (skip s k) (a + N k) xs b) :
    Within s a xs (piece s a x k + b) := by
  induction k generalizing s a with
  | zero => rw [piece,za]; rw [N,az] at h; exact h
  | succ k ih =>
    rw [skip, N, ac (N k), ← aa] at h
    rw [piece,aa]
    exact pay (ih (nextPos hs) h) m hs

theorem assignedWithin (arch : Archimedean F) (hs : s.Positive) {c : Cuts}
    (t : Assigned s a c xs b) : Within s a xs b := by
  induction t with
  | stop x => exact (singleWithin arch hs x _ _).mpr (refl _)
  | @step s a k c xs v x e ih =>
    rw [← pieceExact hs]
    exact payRun hs List.mem_cons_self _ (withinSub (ih (skipPos hs _))
      (fun _ m => List.mem_cons_of_mem _ m))

end Prefix
