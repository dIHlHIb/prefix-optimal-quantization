import Voronoi

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {s : Law F} {a b v : F} {xs : List F} {c : Cuts} {n : Nat}

/-- The mean lies strictly before the next block. -/
theorem meanBound (hs : s.Positive) (k : Nat) : (front s k).mean < N (k+1) := by
  induction k generalizing s with
  | zero => rw [n1]; exact pos
  | succ k ih =>
    let m := (front (next s) k).mass
    let y := 1 + (front (next s) k).mean
    have g := (frontGood (nextPos hs) k).1
    have h : 0 < head s + m := sumPos (headPos hs) g.1
    have p : 0 < y := ltr pos (rise _ g.2.1)
    have u : m*y/(head s+m) < y := by
      apply (mulLt h).mp
      rw [mc (_+m), divMul _ h, rd, ac]
      exact inc _ (prodPos (headPos hs) p)
    apply tr u
    change 1 + (front (next s) k).mean < N (k+1) + 1
    rw [ac (N _)]
    exact (addLt _).mpr (ih (nextPos hs))

/-- Realization with exactly the right number of strictly ordered centers. -/
theorem orderedMeans (hs : s.Positive) (a : F) (c : Cuts) :
    ∃ xs : List F, Assigned s a c xs (loss s c) ∧ xs.length = c.length+1 ∧
      xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, a ≤ x := by
  have center (u : Block F) (g : 0 < u.mass) (b : F) :
      atCenter u (b + u.mean + -b) = u.err := by
    apply (atMean g _).mpr
    rw [aa, shift]
  induction c generalizing s a with
  | nil =>
    have g := (lastGood hs).1
    have t := Assigned.stop (s := s) (a := a) (a + (last s.w s.ps).mean)
    rw [center _ g.1] at t
    refine ⟨_,t,rfl,by simp,?_⟩
    simpa using rise a g.2.1
  | cons k c ih =>
    obtain ⟨xs,t,l,o,v⟩ := ih (skipPos hs (k+1)) (a + N (k+1))
    have g := (frontGood hs k).1
    have q := Assigned.step (s:=s) (a:=a) (k:=k) (a + (front s k).mean) t
    rw [center _ g.1] at q
    refine ⟨_,q,by simp [l],List.pairwise_cons.mpr ⟨?_,o⟩,?_⟩
    · exact fun z m => ltr ((addLt _).mpr (meanBound hs k)) (v z m)
    · intro z m
      rcases List.mem_cons.mp m with rfl | m
      · exact rise _ g.2.1
      · exact chain (we (inc _ (np (by omega)))) (v z m)

/-- Add a center by peeling one atom from the infinite cell. -/
theorem improve (hs : s.Positive) (c : Cuts) :
    ∃ d : Cuts, d.length = c.length+1 ∧ loss s d < loss s c := by
  induction c generalizing s with
  | nil =>
    refine ⟨[0], rfl, ?_⟩
    rw [peel]
    obtain ⟨_|⟨p,ps⟩,w⟩ := s
    · change half w * N 4 < w * N 4
      rw [mc,mc w]
      exact (mulLt (np (by decide))).mpr (smaller hs.2)
    · let u := last w ps
      have g : Good u := (lastGood (nextPos hs)).1
      have y := ltr pos (rise _ g.2.1)
      change u.err < price p u.mass * sq (1 + u.mean) + u.err
      rw [ac]
      exact inc _ (prodPos (pricePos (headPos hs) g.1) (prodPos y y))
  | cons k c ih =>
    obtain ⟨d,l,e⟩ := ih (skipPos hs (k+1))
    exact ⟨k::d, by simp [l], (addLt _).mpr e⟩

theorem spend (hs : s.Positive) (c : Cuts) (lt : c.length+1 < n) :
    ∃ d : Cuts, d.length+1 = n ∧ loss s d < loss s c := by
  obtain ⟨k,rfl⟩ : ∃ k, n = c.length+2+k := ⟨n-(c.length+2),by omega⟩
  induction k with
  | zero =>
    obtain ⟨d,l,e⟩ := improve hs c
    exact ⟨d,by omega,e⟩
  | succ k ih =>
    obtain ⟨d,l,e⟩ := ih (by omega)
    obtain ⟨z,j,u⟩ := improve hs d
    exact ⟨z,by omega,tr u e⟩

/-- Reduction theorem for an arbitrary center tuple and budget. If the
output has the same cost, that very tuple realizes the returned partition. -/
theorem reduceCenters (arch : Archimedean F) (hs : s.Positive)
    (ord : xs.Pairwise (· < ·)) (w : Within s a xs b) :
    ∃ c : Cuts, c.length+1 = xs.length ∧ loss s c ≤ b ∧
      (loss s c = b → Assigned s a c xs b) := by
  obtain ⟨c,ys,v,t,e,l,eq⟩ := intervals arch hs ord w
  have q := (assignedLower hs t).1
  by_cases h : c.length+1 = xs.length
  · refine ⟨c,h,chain q e,fun z => ?_⟩
    have r : v = b := anti e (by rw [← z]; exact q)
    rw [eq h,r] at t
    exact t
  · obtain ⟨d,k,g⟩ := spend hs c (show c.length+1 < xs.length by omega)
    have u := ltr g (chain q e)
    exact ⟨d,k,we u,fun z => (irr _ (z ▸ u)).elim⟩

/-- Every optimal cut vector is realized by an optimal tuple for the
unrestricted objective. -/
theorem toCenters (arch : Archimedean F) (hs : s.Positive) (len : c.length+1 = n)
    (opt : Optimal s c) :
    ∃ xs, BestCenters s n xs (loss s c) ∧ Assigned s 1 c xs (loss s c) := by
  obtain ⟨xs,t,l,o,_⟩ := orderedMeans hs 1 c
  refine ⟨xs,⟨l.trans len,o,assignedWithin arch hs t,?_⟩,t⟩
  intro ys ly oy u bound
  obtain ⟨d,ld,g,_⟩ := reduceCenters arch hs oy bound
  exact chain (opt d (by omega)) g

/-- Every optimal tuple for the unrestricted objective is attained on
a partition into exactly n occupied cells, at the cell means. -/
theorem toAssignment (arch : Archimedean F) (hs : s.Positive) (h : BestCenters s n xs v) :
    ∃ c, BestAssignment s n c xs v := by
  obtain ⟨l,o,g,b⟩ := h
  obtain ⟨c,k,r,t⟩ := reduceCenters arch hs o g
  have u (d : Cuts) (ld : d.length+1 = n) : v ≤ loss s d := by
    obtain ⟨ys,e,ly,oy,_⟩ := orderedMeans hs 1 d
    exact b ys (ly.trans ld) oy _ (assignedWithin arch hs e)
  exact ⟨c,k.trans l,t (anti r (u c (k.trans l))),
    fun d _ _ ld a => chain (u d ld) (assignedLower hs a).1⟩

theorem nearestConjecture15 (arch : Archimedean F) : NearestConjecture15 F := by
  intro k n ps hk hn perm
  let s : Law F := ⟨ps, dyad 1 k⟩
  have hs : s.Positive := by
    refine ⟨fun p h => ?_,dyPos pos _⟩
    have t := perm.mem_iff.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
    exact dyPos pos _
  have r := conjecture15 k n ps hk hn perm
  obtain ⟨c,xs,v,b⟩ := r.1
  obtain ⟨ys,g,_⟩ := toCenters arch hs b.1 (bestCuts hs b).1
  refine ⟨⟨ys,_,g⟩,fun zs u best => ?_⟩
  obtain ⟨d,e⟩ := toAssignment arch hs best
  exact r.2 d zs u e

#print axioms reduceCenters
#print axioms toCenters
#print axioms toAssignment
#print axioms nearestConjecture15
end Prefix
