import Transfer
import Rationals

/-!
The exact threshold and its interpretation for real centers in one statement.
The only additional property needed for the interpretation by infinite sums
is Archimedeanness. The concrete rationals satisfy it by Rational.arch.
-/
namespace Prefix

variable {F : Type} [Scalar F]

/-- Every minimizing cut vector is realized at the indicated cost by
a minimizing ordered tuple, and conversely. The second direction covers
all minimizing tuples. -/
def Correspondence (s : Law F) (n : Nat) : Prop :=
  (∀ c : Cuts, c.length+1 = n →
    (Optimal s c ↔ ∃ xs, BestCenters s n xs (loss s c) ∧ Assigned s 1 c xs (loss s c))) ∧
  (∀ xs v, BestCenters s n xs v → ∃ c : Cuts,
    c.length+1 = n ∧ Optimal s c ∧ v = loss s c ∧ Assigned s 1 c xs v ∧
    ∀ r, Isolates r c → Fixed 1 r xs)

theorem correspondence (arch : Archimedean F) {s : Law F} (hs : s.Positive) (n : Nat) :
    Correspondence s n := by
  constructor
  · intro c len
    refine ⟨toCenters arch hs len,?_⟩
    rintro ⟨xs,b,_⟩ d ld
    obtain ⟨ys,t,l,o,_⟩ := orderedMeans hs 1 d
    exact b.2.2.2 ys (by omega) o _ (assignedWithin arch hs t)
  · intro xs v h
    obtain ⟨c,t⟩ := toAssignment arch hs h
    obtain ⟨opt,e,f⟩ := bestCuts hs t
    exact ⟨c,t.1,opt,e,t.2.1,f⟩

/-- The table with the minimum price supplied by the theorem itself. -/
theorem thresholdAndCenters (arch : Archimedean F) (s : Law F) (m : Nat)
    (hs : s.Positive) (hl : 1 ≤ s.ps.length) (hm : 3 ≤ m) :
    (∃ H, Minimum H (prices s.w s.ps) ∧ ExactThreshold s m H) ∧
    Correspondence s (s.ps.length + m) := by
  obtain ⟨H,g⟩ := leastPrice (w := s.w) hl
  exact ⟨⟨H,g,exactThreshold s m H hs hl hm g⟩,correspondence arch hs _⟩

theorem rationalThresholdAndCenters (s : Law Rational.Q) (m : Nat)
    (hs : s.Positive) (hl : 1 ≤ s.ps.length) (hm : 3 ≤ m) :
    (∃ H, Minimum H (prices s.w s.ps) ∧ ExactThreshold s m H) ∧
    Correspondence s (s.ps.length + m) :=
  thresholdAndCenters Rational.arch s m hs hl hm

theorem rationalNearest : NearestConjecture15 Rational.Q :=
  nearestConjecture15 Rational.arch

#print axioms thresholdAndCenters
#print axioms rationalThresholdAndCenters
#print axioms rationalNearest
end Prefix
