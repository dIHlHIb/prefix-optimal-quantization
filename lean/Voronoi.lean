import Nearest

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {s : Law F} {a b u v x y : F} {xs : List F}

private theorem diff (h : u < v) : 0 < v + -u := by
  have t := (addLt (-u)).mpr h
  rwa [na,ac] at t

private theorem squares (u v : F) :
    sq u + (v + -u)*(u+v) = sq v := by
  apply cancelAdd (a := u*(u+v))
  rw [alc, ← rd, shift]
  simp only [sq,dist,mc,aa,ac,alc]

private theorem doubleShift (x y a : F) :
    (x + -a) + (y + -a) = x+y + -(a+a) := by
  have e : -(a+a) = -a + -a := by
    apply cancelAdd (a := a+a)
    rw [an,aa,alc a (-a),an,az,an]
  rw [e]; simp only [aa,ac,alc]

theorem before (hs : s.Positive) (h : x < y) (g : a+a ≤ x+y) :
    atom s a x ≤ atom s a y := by
  have t : 0 ≤ (x + -a) + (y + -a) := by
    rw [doubleShift, ← move, az]; exact g
  have z := nn (we (diff (show x + -a < y + -a by rw [ac x,ac y]; exact (addLt _).mpr h))) t
  have m := rise (sq (x + -a)) z
  rw [squares] at m
  exact times (headPos hs) m

theorem after (hs : s.Positive) (h : x < y) (g : x+y ≤ a+a) :
    atom s a y ≤ atom s a x := by
  have t := plusL g (-(a+a))
  rw [an, ← doubleShift] at t
  have z := times (diff (show x + -a < y + -a by rw [ac x,ac y]; exact (addLt _).mpr h)) t
  have m := plusR (sq (x + -a)) z
  rw [squares,mz,az] at m
  exact times (headPos hs) m

private theorem discard (hs : s.Positive) (h : x < y) (g : x+y ≤ a+a)
    (w : Within s a (x::y::xs) b) : Within s a (y::xs) b := by
  intro j
  have r := w j
  clear w
  induction j generalizing s a b with
  | zero => exact r
  | succ j ih =>
    obtain ⟨z,m,t⟩ := r
    have q := we (inc a pos)
    have e := ih (nextPos hs) (chain g (plus q q)) t
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨y,List.mem_cons_self, canMono e (plusR _ (negLe (after hs h g)))⟩
    · exact ⟨z,m,e⟩

private theorem firstRun (arch : Archimedean F) (hs : s.Positive)
    (ord : (x::y::xs).Pairwise (· < ·)) (w : Within s a (x::y::xs) b) :
    ∃ k : Nat, ∃ r : F, Within (skip s k) (a + N k) (y::xs) r ∧ piece s a x k + r ≤ b := by
  obtain ⟨f,t⟩ := arch 1 (x+y + -(a+a)) pos
  rw [mo] at t
  have bound : x+y ≤ (a+N f)+(a+N f) := by
    have z := plusL (we t) (a+a)
    rw [subAdd] at z
    have nf : (0:F) ≤ N f := by
      cases f with
      | zero => exact refl _
      | succ k => exact we (np (by omega))
    have u := chain z (rise _ nf)
    simp only [aa,ac,alc] at u ⊢
    exact u
  clear t
  have p := (List.pairwise_cons.mp ord).1
  have xy := p y List.mem_cons_self
  induction f generalizing s a b with
  | zero =>
    rw [N,az] at bound
    exact ⟨0,b,by rw [N,az]; exact discard hs xy bound w,by rw [piece,za]; exact refl _⟩
  | succ f ih =>
    by_cases g : x+y ≤ a+a
    · exact ⟨0,b,by rw [N,az]; exact discard hs xy g w,by rw [piece,za]; exact refl _⟩
    have mid : a+a ≤ x+y := flip (fun h => g (we h))
    have low : ∀ z ∈ x::y::xs, atom s a x ≤ atom s a z := by
      intro z m
      rcases List.mem_cons.mp m with rfl | m
      · exact refl _
      have yz : y ≤ z := by
        rcases List.mem_cons.mp m with rfl | mz
        · exact refl _
        · exact we ((List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 _ mz)
      exact before hs (p z m) (chain mid (plusR _ yz))
    rw [N, ac (N f), ← aa a 1] at bound
    obtain ⟨k,r,tail,budget⟩ := ih (nextPos hs) (consume w low) bound
    refine ⟨k+1,r,?_,?_⟩
    · rw [skip,N,ac (N k),← aa]; exact tail
    · rw [piece,aa]; exact move.mpr budget

/-- A budget for sorted centers gives an actual interval assignment within
that budget, possibly using fewer centers. If all are used, order is preserved. -/
theorem intervals (arch : Archimedean F) (hs : s.Positive)
    (ord : xs.Pairwise (· < ·)) (w : Within s a xs b) :
    ∃ (c : Cuts) (ys : List F) (v : F), Assigned s a c ys v ∧ v ≤ b ∧
      c.length + 1 ≤ xs.length ∧ (c.length + 1 = xs.length → ys = xs) := by
  induction xs generalizing s a b with
  | nil =>
    have := w 1
    simp [Can] at this
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact ⟨[],[x],_,.stop x,(singleWithin arch hs x a b).mp w,by simp,fun _ => rfl⟩
    | cons y ys =>
      obtain ⟨k,r,t,g⟩ := firstRun arch hs ord w
      obtain ⟨c,zs,v,d,e,l,u⟩ := ih (skipPos hs k) (List.pairwise_cons.mp ord).2 t
      simp only [List.length_cons] at l u
      cases k with
      | zero =>
        rw [N,az] at d
        rw [piece,za] at g
        exact ⟨c,zs,v,d,chain e g,by simp; omega,fun h => by simp at h; omega⟩
      | succ k =>
        rw [pieceExact hs] at g
        refine ⟨k::c,x::zs,_,.step x d,chain (plusR _ e) g,by simp; omega,fun h => ?_⟩
        simp only [List.length_cons] at h
        rw [u (by omega)]

end Prefix
