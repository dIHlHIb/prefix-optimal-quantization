/-
Exact squared-error calculations, with denominators cleared.
Integer masses cover rational masses after rescaling. The independent
ordered-field development starts in Statement.lean and ends in Results.lean.
-/
namespace Distortion

/-- Multiply the cost at the rational center x/y by y².
The two sites are 0 and 1. -/
def costNum (a b x y : Int) := a*x*x + b*(y-x)*(y-x)

/-- Completing the square without division. -/
theorem square (a b x y : Int) :
    (a+b) * costNum a b x y =
    a*b*y*y + ((a+b)*x-b*y)*((a+b)*x-b*y) := by
  simp only [costNum, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- At the mean b/(a+b), cross multiplication gives the price ab/(a+b). -/
theorem at_mean (a b : Int) :
    (a+b) * costNum a b b (a+b) = a*b*(a+b)*(a+b) := by
  rw [square, Int.mul_comm (a+b) b, Int.sub_self, Int.zero_mul, Int.add_zero]

/-- Strict off the mean. Both sides compare after multiplication by
the positive common denominator (a+b)y². -/
theorem off_mean (a b x y : Int) (hne : (a+b)*x ≠ b*y) :
    a*b*y*y < (a+b) * costNum a b x y := by
  rw [square]
  have h : 0 < ((a+b)*x-b*y)*((a+b)*x-b*y) := by
    by_cases h : 0 < (a+b)*x-b*y
    · exact Int.mul_pos h h
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  omega

/-- Cost of the pure tail in units of 1/(420·2^m), for first mass 1.
The formula is used at m ≥ 1. The case m=1 comes from the infinite moments. -/
def units (m : Nat) := if m = 1 then 3360 else 2240

/-- Four times the next scaled cost to avoid division, for a first
cell of length 1, 2 or 3. The fourth entry bounds all lengths ≥ 4.
The prices before scaling are 0, 1/3, 13/14, and 97/60. -/
def first (m : Nat) := 4 * units m
def second (m : Nat) := 560 * 2^(m+1) + 2 * units m
def third (m : Nat) := 1560 * 2^(m+1) + units m
def fourBound (m : Nat) := 2716 * 2^(m+1)

/-- The proposed values solve the tail minimization step. Start with
one center, then length 2 wins, then 1 and 2 tie, then 1 alone wins. -/
theorem tail_step (m : Nat) (hm : 1 ≤ m) :
    let best := 4 * units (m+1)
    best = min (first m) (second m) ∧
    best < third m ∧ best < fourBound m ∧
    (first m = best ↔ m ≥ 2) ∧ (second m = best ↔ m ≤ 2) := by
  by_cases h : m = 1
  · subst m; decide
  by_cases h' : m = 2
  · subst m; decide
  have p : 16 ≤ 2^(m+1) :=
    Nat.pow_le_pow_right (n := 2) (i := 4) (by decide) (by omega)
  have hn : m+1 ≠ 1 := by omega
  dsimp only
  simp only [first, second, third, fourBound, units, h, hn, if_false]
  rw [Nat.min_eq_left (by omega)]
  refine ⟨rfl, ?_, ?_, ⟨fun _ => by omega, fun _ => True.intro⟩, ?_⟩
  · omega
  · omega
  · constructor <;> intro hh <;> omega

/-- D(m,w) = 16w/(3·2^m). Halving is a reference identity for all m.
D is the minimum tail cost for m ≥ 2 only. -/
def denom (m : Nat) := 3 * 2^m

theorem D_halving (w m : Nat) :
    16*w * (2 * denom m) = 16*w * denom (m+1) := by
  unfold denom
  rw [Nat.pow_succ]
  congr 1
  omega

/-- The comparison numerator for the pair plus the cheaper tail
against isolation, over the common denominator (a+b)·3·2^m. -/
def merged (a b w m : Nat) := a*b*denom m + 8*w*(a+b)
def isolated (a b w : Nat) := 16*w*(a+b)

theorem comparison (a b w m : Nat) :
    (merged a b w m < isolated a b w ↔ a*b*denom m < 8*w*(a+b)) ∧
    (merged a b w m = isolated a b w ↔ a*b*denom m = 8*w*(a+b)) ∧
    (merged a b w m > isolated a b w ↔ a*b*denom m > 8*w*(a+b)) := by
  simp only [merged, isolated, Nat.mul_assoc]
  omega

/-- Every adjacent pair through the boundary in the permutation family
satisfies a ≥ 2w and b ≥ w. Its price strictly exceeds D/2 for m ≥ 3. -/
theorem permutation_strict (a b w m : Nat) (hw : 0 < w)
    (ha : 2*w ≤ a) (hb : w ≤ b) (hm : 3 ≤ m) :
    8*w*(a+b) < a*b*denom m := by
  have p := Nat.mul_le_mul_right b ha
  have q := Nat.mul_le_mul_left a hb
  have pos := Nat.mul_pos (show 0 < a by omega) (show 0 < b by omega)
  have bound : 24 ≤ denom m :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) hm)
  have low := Nat.mul_le_mul_left (a*b) bound
  rw [Nat.mul_comm (a*b) 24] at low
  rw [Nat.mul_assoc] at p
  rw [Nat.mul_comm a w] at q
  rw [Nat.mul_assoc, Nat.mul_add w]
  omega

example : merged 1 2 2 3 = isolated 1 2 2 := by decide

#print axioms square
#print axioms at_mean
#print axioms off_mean
#print axioms tail_step
#print axioms D_halving
#print axioms comparison
#print axioms permutation_strict
end Distortion
