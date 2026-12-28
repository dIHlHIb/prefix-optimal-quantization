import Statement

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {a b c d : F}

theorem refl (a : F) : a ≤ a := weak.mpr (.inr rfl)
theorem we (h : a < b) : a ≤ b := weak.mpr (.inl h)
theorem ltr (h : a < b) (g : b ≤ c) : a < c := by
  rcases weak.mp g with g | rfl
  · exact tr h g
  · exact h
theorem rlt (h : a ≤ b) (g : b < c) : a < c := by
  rcases weak.mp h with h | rfl
  · exact tr h g
  · exact g
theorem chain (h : a ≤ b) (g : b ≤ c) : a ≤ c := by
  rcases weak.mp h with h | rfl
  · exact we (ltr h g)
  · exact g
theorem anti (h : a ≤ b) (g : b ≤ a) : a = b := by
  rcases weak.mp h with h | h
  · exact (irr _ (ltr h g)).elim
  · exact h
theorem flip (h : ¬a < b) : b ≤ a := by
  rcases tri a b with l | rfl | r
  · contradiction
  · exact refl _
  · exact we r
theorem cancelAdd (h : a + b = a + c) : b = c := by
  rcases tri b c with l | e | g
  · have := (addLt a).mpr l
    rw [h] at this
    exact (irr _ this).elim
  · exact e
  · have := (addLt a).mpr g
    rw [h] at this
    exact (irr _ this).elim
theorem cancelMul (ha : 0 < a) (h : a * b = a * c) : b = c := by
  rcases tri b c with l | e | g
  · have := (mulLt ha).mpr l
    rw [h] at this
    exact (irr _ this).elim
  · exact e
  · have := (mulLt ha).mpr g
    rw [h] at this
    exact (irr _ this).elim

theorem za (a : F) : 0 + a = a := by rw [ac, az]
theorem om (a : F) : 1 * a = a := by rw [mc, mo]
theorem na (a : F) : -a + a = 0 := by rw [ac, an]
theorem mz (a : F) : a * 0 = 0 := by
  apply cancelAdd (a := a * 0)
  rw [← dist, az, az]
theorem zm (a : F) : 0 * a = 0 := by rw [mc, mz]
theorem rd (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mc, dist, mc c a, mc c b]
theorem alc (a b c : F) : a + (b + c) = b + (a + c) := by rw [← aa, ac a b, aa]
theorem mlc (a b c : F) : a * (b * c) = b * (a * c) := by rw [← ma, mc a b, ma]
theorem shift (a b : F) : a + (b + -a) = b := by rw [alc, an, az]
theorem plusR (a : F) (h : b ≤ c) : a + b ≤ a + c := by
  rcases weak.mp h with l | rfl
  · exact we ((addLt _).mpr l)
  · exact refl _
theorem plusL (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [ac a, ac b]; exact plusR _ h
theorem plus (h : a ≤ b) (g : c ≤ d) : a + c ≤ b + d := chain (plusL h _) (plusR _ g)
theorem inc (a : F) (h : 0 < b) : a < a + b := by
  have := (addLt a).mpr h
  rwa [az] at this
theorem rise (a : F) (h : 0 ≤ b) : a ≤ a + b := by
  have := plusR a h
  rwa [az] at this
theorem sumPos (h : 0 < a) (g : 0 < b) : 0 < a+b := tr h (inc _ g)
theorem prodPos (h : 0 < a) (g : 0 < b) : 0 < a*b := by
  have := (mulLt h).mpr g
  rwa [mz] at this
theorem times (h : 0 < a) (g : b ≤ c) : a*b ≤ a*c := by
  rcases weak.mp g with l | rfl
  · exact we ((mulLt h).mpr l)
  · exact refl _
theorem timesR (h : 0 < c) (g : a ≤ b) : a*c ≤ b*c := by
  rw [mc a, mc b]; exact times h g
theorem nn (h : 0 ≤ a) (g : 0 ≤ b) : 0 ≤ a*b := by
  rcases weak.mp h with l | e
  · have := times l g
    rwa [mz] at this
  · rw [← e, zm]; exact refl _
theorem sqPos (h : a ≠ 0) : 0 < sq a := by
  rcases tri 0 a with l | e | r
  · exact prodPos l l
  · exact (h e.symm).elim
  · have m := (addLt (-a)).mpr r
    rw [na, az] at m
    have n := (mulLt m).mpr r
    rw [mz, ← az (0:F)] at n
    have := (addLt (a*a)).mpr n
    rw [← rd, an, zm, az, az] at this
    exact this
theorem sqNN (a : F) : 0 ≤ sq a := by
  by_cases h : a = 0
  · rw [h, sq, mz]; exact refl _
  · exact we (sqPos h)

theorem clearDiv (g : 0 < b) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; rw [← h, divMul _ g]
  · intro h
    apply cancelMul g
    rw [mc b, divMul _ g, mc b, h]
theorem divPos (h : 0 < a) (g : 0 < b) : 0 < a/b := by
  apply (mulLt g).mp
  rwa [mc b, zm, mc b, divMul _ g]
theorem moveDiv (a b : F) (h : 0 < c) : a*b/c = a*(b/c) := by
  apply (clearDiv h).mpr
  rw [ma, divMul _ h]

theorem n1 : (N 1 : F) = 1 := za _
theorem nadd (i j : Nat) : (N (i+j) : F) = N i + N j := by
  induction j with
  | zero => exact (az _).symm
  | succ j ih => rw [Nat.add_succ, N, ih, aa, ← N]
theorem nmul (i j : Nat) : (N (i*j) : F) = N i * N j := by
  induction j with
  | zero => exact (mz _).symm
  | succ j ih => rw [Nat.mul_succ, nadd, ih, show (N (j+1) : F) = N j + 1 from rfl, dist, mo]
theorem np {i : Nat} (h : 0 < i) : (0 : F) < N i := by
  induction i with
  | zero => contradiction
  | succ i ih =>
    cases i with
    | zero => rw [n1]; exact pos
    | succ i => rw [N]; exact sumPos (ih (by omega)) pos
theorem nlt {i j : Nat} (h : i < j) : (N i : F) < N j := by
  have e : j = i + (j-i) := by omega
  rw [e, nadd]
  exact inc _ (np (by omega))

theorem fp {i j : Nat} (h : 0 < i) (g : 0 < j) : (0 : F) < frac i j :=
  divPos (np h) (np g)
theorem f1 : (frac 1 1 : F) = 1 := by
  unfold frac; rw [n1]; exact (clearDiv pos).mpr (mo _).symm
theorem f0 : (frac 0 1 : F) = 0 := by
  unfold frac; rw [n1]; exact (clearDiv pos).mpr (zm _).symm
theorem intFrac (i : Nat) : (N i : F) = frac i 1 := by
  unfold frac; rw [n1]; exact ((clearDiv pos).mpr (mo _).symm).symm
theorem fm (i j k l : Nat) (g : 0 < j) (h : 0 < l) :
    (frac i j : F) * frac k l = frac (i*k) (j*l) := by
  symm
  apply (clearDiv (np (Nat.mul_pos g h))).mpr
  rw [nmul, nmul, ma, mlc (frac k l), ← ma, ← ma]
  unfold frac
  rw [divMul _ (np g), ma, divMul _ (np h)]
theorem fa (i j k l : Nat) (g : 0 < j) (h : 0 < l) :
    (frac i j : F) + frac k l = frac (i*l+k*j) (j*l) := by
  symm
  apply (clearDiv (np (Nat.mul_pos g h))).mpr
  rw [nmul j l, rd, ← ma, mc (N j) (N l), ← ma, nadd, nmul, nmul]
  unfold frac
  rw [divMul _ (np g), divMul _ (np h)]
theorem feq {i j k l : Nat} (g : 0 < j) (h : 0 < l) (e : i*l = k*j) :
    (frac i j : F) = frac k l := by
  unfold frac
  apply (clearDiv (np g)).mpr
  apply cancelMul (np h)
  rw [mc (N l), mc (N l), ma, mc (N j), ← ma, divMul _ (np h), ← nmul, ← nmul, e]
theorem flt {i j k l : Nat} (g : 0 < j) (h : 0 < l) (e : i*l < k*j) :
    (frac i j : F) < frac k l := by
  apply (mulLt (np g)).mp
  apply (mulLt (np h)).mp
  unfold frac
  rw [mc (N j), divMul _ (np g), mlc, mc (N l) (_ / _), divMul _ (np h),
      mc (N l), mc (N j), ← nmul, ← nmul]
  exact nlt e

macro "fractions" : tactic =>
  `(tactic| (simp (disch := decide) only [fa, fm]; apply feq <;> decide))

theorem halves (x : F) : half x + half x = x := by
  unfold half
  rw [← dist, show (frac 1 2 : F) + frac 1 2 = 1 by rw [← f1]; fractions, mo]
theorem hp (h : 0 < a) : 0 < half a := prodPos h (fp (by decide) (by decide))
theorem smaller (h : 0 < a) : half a < a := by
  have := inc (half a) (hp h)
  rwa [halves] at this
theorem dyPos (h : 0 < a) (m : Nat) : 0 < dyad a m := by
  induction m with
  | zero => exact h
  | succ m ih => exact hp ih
theorem dyLe (h : 0 < a) {m n : Nat} (g : m ≤ n) : dyad a n ≤ dyad a m := by
  induction g with
  | refl => exact refl _
  | @step n _ ih => exact chain (we (smaller (dyPos h n))) ih

theorem Dpos (h : 0 < a) (m : Nat) : 0 < D a m :=
  prodPos (dyPos h m) (fp (by decide) (by decide))
theorem Dstep (a : F) (m : Nat) : D a (m+1) = half (D a m) := by
  unfold D; rw [dyad, half, half, ma, ma, mc (frac 1 2)]
theorem Dhalf (a : F) (m : Nat) : D (half a) m = half (D a m) := by
  induction m with
  | zero => exact Dstep a 0
  | succ m ih => rw [Dstep, ih, Dstep]
theorem Dle (h : 0 < a) {m n : Nat} (g : m ≤ n) : D a n ≤ D a m :=
  timesR (fp (by decide) (by decide)) (dyLe h g)
theorem Dtwo (a : F) : D a 2 = a * frac 4 3 := by
  simp only [D, dyad, half, ma]
  congr 1
  fractions
theorem Dthree (a : F) : D a 3 = a * frac 2 3 := by
  rw [Dstep, Dtwo, half, ma]
  congr 1
  fractions
theorem Dfour (a : F) : D a 4 = a * frac 1 3 := by
  rw [Dstep, Dthree, half, ma]
  congr 1
  fractions

end Prefix
