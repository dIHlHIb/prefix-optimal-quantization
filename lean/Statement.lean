/-
Author: dIHlHIb. AI-generated. No human review.
The model and the two statements. No library beyond Lean's prelude.
-/
namespace Prefix

/-- The ordered field laws we use. Division is needed only by positive elements.
This lets the same proof work with rational data and with arbitrary real centers. -/
class Scalar (F : Type) extends Zero F, OfNat F 1, Add F, Mul F, Neg F, Div F, LT F, LE F where
  aa (a b c : F) : a + b + c = a + (b + c)
  ac (a b : F) : a + b = b + a
  az (a : F) : a + 0 = a
  an (a : F) : a + -a = 0
  ma (a b c : F) : a * b * c = a * (b * c)
  mc (a b : F) : a * b = b * a
  mo (a : F) : a * 1 = a
  dist (a b c : F) : a * (b + c) = a * b + a * c
  tr {a b c : F} : a < b → b < c → a < c
  irr (a : F) : ¬a < a
  tri (a b : F) : a < b ∨ a = b ∨ b < a
  weak {a b : F} : a ≤ b ↔ a < b ∨ a = b
  pos : (0 : F) < 1
  addLt (a : F) {b c : F} : a + b < a + c ↔ b < c
  mulLt {a b c : F} : 0 < a → (a * b < a * c ↔ b < c)
  divMul (a : F) {b : F} : 0 < b → a / b * b = a

variable {F : Type} [Scalar F]

def N : Nat → F
  | 0 => 0
  | n+1 => N n + 1

def frac (a b : Nat) : F := N a / N b
def half (x : F) := x * frac 1 2
def dyad (w : F) : Nat → F
  | 0 => w
  | n+1 => half (dyad w n)

/-- D = (16w/3) 2^(-m). -/
def D (w : F) (m : Nat) := dyad w m * frac 16 3

def price (p q : F) := p * q / (p + q)

structure Law (F : Type) where
  ps : List F
  w : F

def Law.Positive (s : Law F) := (∀ p ∈ s.ps, 0 < p) ∧ 0 < s.w

def head : Law F → F
  | ⟨[], w⟩ => w
  | ⟨p::_, _⟩ => p

def next : Law F → Law F
  | ⟨[], w⟩ => ⟨[], half w⟩
  | ⟨_::ps, w⟩ => ⟨ps, w⟩

def skip (s : Law F) : Nat → Law F
  | 0 => s
  | i+1 => skip (next s) i

def prices (w : F) : List F → List F
  | [] => []
  | p::ps => price p (head ⟨ps,w⟩) :: prices w ps

def Minimum (h : F) (l : List F) := h ∈ l ∧ ∀ x ∈ l, h ≤ x

/-- Mean relative to the leftmost site, unnormalized sum of squares at the mean. -/
structure Block (F : Type) where
  mass : F
  mean : F
  err : F

def single (p : F) : Block F := ⟨p, 0, 0⟩
def sq (x : F) := x * x

/-- Put a new site of weight p one unit before the block. -/
def put (p : F) (b : Block F) : Block F :=
  ⟨p + b.mass, b.mass * (1 + b.mean) / (p + b.mass),
   price p b.mass * sq (1 + b.mean) + b.err⟩

/-- Exactly k+1 sites. -/
def front (s : Law F) : Nat → Block F
  | 0 => single (head s)
  | k+1 => put (head s) (front (next s) k)

/-- Infinite last cell. Raw moments of the translated pure tail are
2w, 2w, 6w, so the mean is 1 and the cost at that mean is 4w. -/
def last (w : F) : List F → Block F
  | [] => ⟨w * N 2, 1, w * N 4⟩
  | p::ps => put p (last w ps)

/-- Every list denotes a partition. Each entry is a finite length minus
one. The infinite remainder is compulsory. There are cuts.length+1 cells. -/
abbrev Cuts := List Nat

def loss (s : Law F) : Cuts → F
  | [] => (last s.w s.ps).err
  | k::ks => (front s k).err + loss (skip s (k+1)) ks

def Isolates : Nat → Cuts → Prop
  | 0, _ => True
  | _+1, [] => False
  | l+1, k::ks => k = 0 ∧ Isolates l ks

def Optimal (s : Law F) (c : Cuts) :=
  ∀ d : Cuts, d.length = c.length → loss s c ≤ loss s d

/-- All three rows, including attainment. The second witness at the tie does
not isolate the prefix, and one of its first s.ps.length cells has two sites. -/
def ExactThreshold (s : Law F) (m : Nat) (H : F) : Prop :=
  let n := s.ps.length + m
  let d := D s.w m
  let feasible := fun c : Cuts => c.length + 1 = n
  let iso := Isolates s.ps.length
  (∃ c, feasible c ∧ iso c ∧ loss s c = d) ∧
  (∀ c, feasible c → iso c → d ≤ loss s c) ∧
  (half d < H →
    (∃ c, feasible c ∧ Optimal s c ∧ loss s c = d) ∧
    ∀ c, feasible c → Optimal s c → iso c ∧ loss s c = d) ∧
  (H = half d →
    (∃ c, feasible c ∧ Optimal s c ∧ iso c ∧ loss s c = d) ∧
    (∃ c, feasible c ∧ Optimal s c ∧ ¬iso c ∧ 1 ∈ c.take s.ps.length ∧ loss s c = d) ∧
    ∀ c, feasible c → Optimal s c → loss s c = d) ∧
  (H < half d →
    (∃ c, feasible c ∧ Optimal s c ∧ loss s c < d) ∧
    ∀ c, feasible c → Optimal s c → ¬iso c ∧ loss s c < d)

/-- The main theorem, with H the minimum including the boundary pair. -/
def ThresholdStatement (F : Type) [Scalar F] : Prop :=
  ∀ (s : Law F) (m : Nat) (H : F), s.Positive → 1 ≤ s.ps.length → 3 ≤ m →
    Minimum H (prices s.w s.ps) → ExactThreshold s m H

/-- A center x in coordinates relative to the start of this block. -/
def atCenter (b : Block F) (x : F) := b.err + b.mass * sq (x + -b.mean)

/-- Total cost at arbitrary centers, in site order, with absolute
coordinates. The starting site is a. -/
inductive Assigned : Law F → F → Cuts → List F → F → Prop where
  | stop {s : Law F} {a : F} (x : F) : Assigned s a [] [x] (atCenter (last s.w s.ps) (x + -a))
  | step {s : Law F} {a : F} {k : Nat} {c : Cuts} {xs : List F} {v : F} (x : F) :
    Assigned (skip s (k+1)) (a + N (k+1)) c xs v →
    Assigned s a (k::c) (x::xs) (atCenter (front s k) (x + -a) + v)

def BestAssignment (s : Law F) (n : Nat) (c : Cuts) (xs : List F) (v : F) :=
  c.length + 1 = n ∧ Assigned s 1 c xs v ∧
  ∀ (d : Cuts) ys u, d.length + 1 = n → Assigned s 1 d ys u → v ≤ u

/-- The first r centers in order are a, a+1, ..., a+r-1. -/
def Fixed (a : F) : Nat → List F → Prop
  | 0, _ => True
  | _+1, [] => False
  | r+1, x::xs => x = a ∧ Fixed (a+1) r xs

def permuted (k : Nat) : List F :=
  (List.range (k-1)).map (fun i => dyad (1 : F) (i+1))

/-- Conjecture 1.5, for the interval-assignment formulation. -/
def Conjecture15 (F : Type) [Scalar F] : Prop :=
  ∀ (k n : Nat) (ps : List F), 2 ≤ k → k+2 ≤ n → ps.Perm (permuted k) →
    let s : Law F := ⟨ps, dyad 1 k⟩
    (∃ c xs v, BestAssignment s n c xs v) ∧
    ∀ c xs v, BestAssignment s n c xs v → Fixed 1 (n-3) xs

end Prefix
