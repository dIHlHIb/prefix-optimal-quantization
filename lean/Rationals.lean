import Centers
import Moments

/-! A concrete model, using integer fractions modulo cross multiplication.
There is no dependency on a rational-number or analysis library. -/
namespace Prefix
namespace Rational

structure Rep where
  n : Int
  d : Int
  pos : 0 < d

def rel (x y : Rep) := x.n * y.d = y.n * x.d
def lt (x y : Rep) := x.n * y.d < y.n * x.d

macro "normalize_int" : tactic =>
  `(tactic| simp only [Int.mul_add, Int.add_mul, Int.mul_zero, Int.zero_mul, Int.one_mul,
     Int.mul_one, Int.add_zero, Int.zero_add, Int.neg_mul, Int.mul_neg, Int.neg_neg,
     Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm])

theorem trans {x y z : Rep} (h : rel x y) (g : rel y z) : rel x z := by
  unfold rel at *
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt y.pos)
  rw [Int.mul_right_comm, h, Int.mul_right_comm, g, Int.mul_right_comm]

instance eqv : Setoid Rep := ⟨rel, ⟨fun _ => rfl,fun h => Eq.symm h,trans⟩⟩
abbrev Q := Quotient eqv
def mk (x : Rep) : Q := Quotient.mk _ x
theorem same {x y : Rep} (h : rel x y) : mk x = mk y := Quotient.sound h

def num (i : Int) : Rep := ⟨i,1,by decide⟩
def sum (x y : Rep) : Rep := ⟨x.n*y.d + y.n*x.d, x.d*y.d, Int.mul_pos x.pos y.pos⟩
def neg (x : Rep) : Rep := ⟨-x.n,x.d,x.pos⟩
def prod (x y : Rep) : Rep := ⟨x.n*y.n, x.d*y.d, Int.mul_pos x.pos y.pos⟩

theorem scale {a b k : Int} (h : 0 < k) : a*k < b*k ↔ a < b :=
  ⟨fun g => Int.lt_of_mul_lt_mul_right g (Int.le_of_lt h),
   fun g => Int.mul_lt_mul_of_pos_right g h⟩

theorem posEq {x y : Rep} (h : rel x y) : 0 < x.n ↔ 0 < y.n := by
  rw [← scale y.pos, ← scale (a:=0) (b:=y.n) x.pos, Int.zero_mul, Int.zero_mul, h]

def inv (x : Rep) : Rep :=
  if h : 0 < x.n then ⟨x.d,x.n,h⟩
  else if g : 0 < -x.n then ⟨-x.d,-x.n,g⟩ else num 0

theorem negEq {x y : Rep} (h : rel x y) : rel (neg x) (neg y) := by
  simp only [rel, neg, Int.neg_mul]; rw [h]

def minus : Q → Q := Quotient.lift (fun x => mk (neg x)) fun _ _ h => same (negEq h)
def recip : Q → Q := Quotient.lift (fun x => mk (inv x)) (by
  intro x y h
  apply same
  change rel x y at h
  by_cases p : 0 < x.n
  · simp only [inv,p,(posEq h).mp p,dif_pos,rel]
    rw [Int.mul_comm, Int.mul_comm y.d,h]
  · have t := mt (posEq h).mpr p
    rw [inv, inv, dif_neg p, dif_neg t]
    have e : 0 < -x.n ↔ 0 < -y.n := posEq (negEq h)
    by_cases r : 0 < -x.n
    · simp only [r,e.mp r,dif_pos,rel,Int.neg_mul,Int.mul_neg,Int.neg_neg]
      rw [Int.mul_comm, Int.mul_comm y.d,h]
    · simp only [r,mt e.mpr r,dif_neg]; rfl)

private theorem swapProd (a b c d : Int) : a*b*(c*d) = a*c*(b*d) := by normalize_int

theorem matchCross {x y u v : Rep} (h : rel x u) (_g : rel y v) :
    x.n*y.d*(u.d*v.d) = u.n*v.d*(x.d*y.d) := by
  rw [swapProd, h]
  normalize_int

def plus : Q → Q → Q := Quotient.lift₂ (fun x y => mk (sum x y)) (by
  intro x y u v h g
  apply same
  simp only [rel,sum,Int.add_mul]
  rw [matchCross h g, Int.mul_comm u.d v.d, matchCross g h, Int.mul_comm y.d x.d])

def times : Q → Q → Q := Quotient.lift₂ (fun x y => mk (prod x y)) (by
  intro x y u v h g
  apply same
  simp only [rel,prod]
  change rel x u at h
  change rel y v at g
  rw [swapProd, h, g, swapProd])

def less : Q → Q → Prop := Quotient.lift₂ lt (by
  intro x y u v h g
  apply propext
  unfold lt
  rw [← scale (Int.mul_pos u.pos v.pos), ← scale (a:=u.n*v.d) (b:=v.n*u.d) (Int.mul_pos x.pos y.pos),
    matchCross h g, Int.mul_comm u.d v.d, matchCross g h, Int.mul_comm y.d x.d])

theorem lessTrans {x y z : Rep} (h : lt x y) (g : lt y z) : lt x z := by
  unfold lt at *
  have a := (scale z.pos).mpr h
  have b := (scale x.pos).mpr g
  rw [Int.mul_right_comm] at b
  rw [Int.mul_right_comm] at a
  apply (scale y.pos).mp
  rw [Int.mul_right_comm z.n]
  exact Int.lt_trans a b

theorem addLt (x y z : Rep) : lt (sum x y) (sum x z) ↔ lt y z := by
  simp only [lt,sum,Int.add_mul]
  have e : x.n*y.d*(x.d*z.d) = x.n*z.d*(x.d*y.d) := by normalize_int
  have m (a b : Int) : a*x.d*(x.d*b) = a*b*(x.d*x.d) := by normalize_int
  rw [e, Int.add_lt_add_iff_left, m, m, scale (Int.mul_pos x.pos x.pos)]

theorem mulLt (x y z : Rep) (g : lt (num 0) x) : lt (prod x y) (prod x z) ↔ lt y z := by
  simp only [lt,num,Int.zero_mul,Int.mul_one] at g
  simp only [lt,prod]
  rw [swapProd, swapProd x.n z.n, Int.mul_comm, Int.mul_comm (x.n*x.d),
    scale (Int.mul_pos g x.pos)]

macro "cross_eq" : tactic =>
  `(tactic| (apply same
             simp only [rel,sum,prod,num,neg]
             normalize_int))

instance rationalScalar : Scalar Q where
  zero := mk (num 0)
  ofNat := mk (num 1)
  add := plus
  neg := minus
  mul := times
  div x y := times x (recip y)
  lt := less
  le x y := less x y ∨ x = y
  aa x y z := Quotient.inductionOn₃ x y z fun a b c => by
    change mk (sum (sum a b) c) = mk (sum a (sum b c))
    cross_eq
  ac x y := Quotient.inductionOn₂ x y fun a b => by
    change mk (sum a b) = mk (sum b a)
    cross_eq
  az x := Quotient.inductionOn x fun a => by
    change mk (sum a (num 0)) = mk a
    cross_eq
  an x := Quotient.inductionOn x fun a => by
    change mk (sum a (neg a)) = mk (num 0)
    apply same
    simp only [rel,sum,neg,num,Int.neg_mul,Int.mul_one,Int.zero_mul]
    omega
  ma x y z := Quotient.inductionOn₃ x y z fun a b c => by
    change mk (prod (prod a b) c) = mk (prod a (prod b c))
    cross_eq
  mc x y := Quotient.inductionOn₂ x y fun a b => by
    change mk (prod a b) = mk (prod b a)
    cross_eq
  mo x := Quotient.inductionOn x fun a => by
    change mk (prod a (num 1)) = mk a
    cross_eq
  dist x y z := Quotient.inductionOn₃ x y z fun a b c => by
    change mk (prod a (sum b c)) = mk (sum (prod a b) (prod a c))
    cross_eq
  tr := by
    intro x y z
    exact Quotient.inductionOn₃ x y z fun a b c => @lessTrans a b c
  irr x := Quotient.inductionOn x fun a => Int.lt_irrefl (a.n*a.d)
  tri x y := Quotient.inductionOn₂ x y fun a b => by
    rcases Int.lt_trichotomy (a.n*b.d) (b.n*a.d) with l | e | g
    · exact .inl l
    · exact .inr (.inl (same e))
    · exact .inr (.inr g)
  weak := Iff.rfl
  pos := show lt (num 0) (num 1) from by unfold lt num; decide
  addLt := by
    intro x y z
    exact Quotient.inductionOn₃ x y z addLt
  mulLt := by
    intro x y z
    exact Quotient.inductionOn₃ x y z mulLt
  divMul := by
    intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ a b =>
      intro h
      change lt (num 0) b at h
      simp only [lt,num,Int.zero_mul,Int.mul_one] at h
      change mk (prod (prod a (inv b)) b) = mk a
      rw [inv,dif_pos h]
      cross_eq

theorem natRep (n : Nat) : (N n : Q) = mk (num (Int.ofNat n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [N,ih]
    change mk (sum (num (Int.ofNat n)) (num 1)) = _
    apply same
    simp [rel,sum,num]

theorem arch : Archimedean Q := by
  intro x y
  induction x,y using Quotient.inductionOn₂ with
  | _ a b =>
    intro h
    change lt (num 0) a at h
    simp only [lt,num,Int.zero_mul,Int.mul_one] at h
    let j := (b.n*a.d).natAbs + 1
    refine ⟨j,?_⟩
    rw [natRep]
    change lt b (prod (num (Int.ofNat j)) a)
    simp only [lt,prod,num,Int.one_mul,Int.mul_assoc]
    have pos := Int.mul_pos h b.pos
    have u := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a.n*b.d by omega)
      (Int.ofNat_nonneg j)
    rw [Int.mul_one] at u
    apply Int.lt_of_lt_of_le _ u
    unfold j
    omega

/-- The concrete rational specializations. -/
theorem threshold : ThresholdStatement Q := exactThreshold
theorem conjecture : Conjecture15 Q := conjecture15
theorem infiniteCell {s : Law Q} (h : s.Positive) (x : Q) :
    IsSum (fun n => partialLast s.w x n s.ps) (atCenter (last s.w s.ps) x) :=
  lastExact arch h x

#print axioms threshold
#print axioms conjecture
#print axioms infiniteCell
end Rational
end Prefix
