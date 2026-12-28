import Existence

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {a b c d : F}

/-- With one extra available cell the suffix has half the threshold.
This is why peeling also controls partitions with many simultaneous joins. -/
theorem floorBound {w : F} {ps : List F} (hs : Law.Positive ⟨ps,w⟩)
    {m : Nat} (hm : 3 ≤ m)
    (lo : ∀ x ∈ prices w ps, half (D w m) ≤ x)
    (c : Cuts) (l : c.length + 1 = ps.length + m) :
    D w m ≤ loss ⟨ps,w⟩ c ∧
    ((∀ x ∈ prices w ps, half (D w m) < x) →
      loss ⟨ps,w⟩ c ≤ D w m → Isolates ps.length c) := by
  induction ps generalizing c m with
  | nil =>
    rw [List.length_nil, Nat.zero_add] at l
    exact ⟨tailLower hs.2 (by omega) c l, fun _ _ => trivial⟩
  | cons p ps ih =>
    have first := lo _ (List.mem_cons_self (a := price p (head ⟨ps,w⟩)) (l := prices w ps))
    have rest : ∀ x ∈ prices w ps, half (D w m) ≤ x :=
      fun x mem => lo x (List.mem_cons_of_mem _ mem)
    cases c with
    | nil => simp at l; omega
    | cons k c =>
      simp only [List.length_cons] at l
      cases k with
      | zero =>
        have r := ih (nextPos hs) hm rest c (by omega)
        rw [peel]
        exact ⟨r.1,fun g e => ⟨rfl,r.2 (fun x mem => g x (List.mem_cons_of_mem _ mem)) e⟩⟩
      | succ k =>
        have lower : ∀ x ∈ prices w ps, half (D w (m+1)) ≤ x := by
          intro x mem
          rw [Dstep]
          exact chain (we (smaller (hp (Dpos hs.2 m)))) (rest x mem)
        have r := (ih (nextPos hs) (by omega) lower (k::c) (by simp; omega)).1
        rw [Dstep] at r
        have j := join hs k c
        have t := plus first r
        rw [halves] at t
        refine ⟨chain t j, fun g e => ?_⟩
        have strict : half (D w m) < price p (head ⟨ps,w⟩) :=
          g _ List.mem_cons_self
        have u := (addLt (half (D w m))).mpr strict
        rw [halves, ac] at u
        exact (irr _ (ltr u (chain (plusR _ r) (chain j e)))).elim

/-- Construct the partition joining any chosen prefix pair, including
the last prefix site with the first site of the tail. -/
theorem mergeHit {w H : F} (hw : 0 < w) (ps : List F) {m : Nat} (hm : 3 ≤ m)
    (mem : H ∈ prices w ps) :
    ∃ c : Cuts, c.length+1 = ps.length+m ∧ ¬Isolates ps.length c ∧
      1 ∈ c.take ps.length ∧ loss ⟨ps,w⟩ c = H + half (D w m) := by
  induction ps with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons p ps ih =>
    rw [prices, List.mem_cons] at mem
    rcases mem with rfl | mem
    · cases ps with
      | nil =>
        obtain ⟨c,l,e⟩ := tailHit (hp hw) (show 2 ≤ m by omega)
        refine ⟨1::c, by simp; omega, by simp [Isolates], by simp, ?_⟩
        rw [loss, pairCost, ← Dhalf]
        exact congrArg (_ + ·) e
      | cons q ps =>
        obtain ⟨c,l,_,e⟩ := isolatedHit hw ps (show 2 ≤ m+1 by omega)
        refine ⟨1::c, by simp; omega, by simp [Isolates], by simp, ?_⟩
        rw [loss, pairCost, ← Dstep]
        exact congrArg (_ + ·) e
    · obtain ⟨c,l,i,t,e⟩ := ih mem
      exact ⟨0::c, by simp; omega, fun k => i k.2, by simp [t], by rw [peel]; exact e⟩

theorem leastPrice {w : F} {ps : List F} (h : 1 ≤ ps.length) :
    ∃ H, Minimum H (prices w ps) := by
  suffices ∀ l : List F, l ≠ [] → ∃ H, Minimum H l by
    apply this
    cases ps with
    | nil => simp at h
    | cons => simp [prices]
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro _
    by_cases e : xs = []
    · subst xs
      exact ⟨x, List.mem_cons_self, by simp [refl]⟩
    obtain ⟨y,g,t⟩ := ih e
    by_cases u : x < y
    · refine ⟨x, List.mem_cons_self, fun z mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact refl _
      · exact chain (we u) (t z mem)
    · refine ⟨y, List.mem_cons_of_mem _ g, fun z mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact flip u
      · exact t z mem

theorem exactThreshold : ThresholdStatement F := by
  rintro ⟨ps,w⟩ m H hs _ hm h
  change Minimum H (prices w ps) at h
  simp only [ExactThreshold]
  obtain ⟨c,l,i,e⟩ := isolatedHit hs.2 ps (show 2 ≤ m by omega)
  obtain ⟨d,ld,ni,t,f⟩ := mergeHit hs.2 ps hm h.1
  have iso := fun z lz iz => (isolatedLower hs.2 ps hm z lz iz).1
  have upper : ∀ z : Cuts, z.length+1 = ps.length+m → Optimal ⟨ps,w⟩ z →
      loss ⟨ps,w⟩ z ≤ D w m := by
    intro z lz o
    rw [← e]
    exact o c (by omega)
  have win (u : half (D w m) ≤ H) (z : Cuts) (lz : z.length+1 = ps.length+m) :
      Optimal ⟨ps,w⟩ z ↔ loss ⟨ps,w⟩ z = D w m := by
    have b := fun y ly => (floorBound hs hm (fun x g => chain u (h.2 x g)) y ly).1
    exact ⟨fun o => anti (upper z lz o) (b z lz),
      fun r y ly => by rw [r]; exact b y (by omega)⟩
  refine ⟨⟨c,l,i,e⟩,iso,?_,?_,?_⟩
  · intro u
    refine ⟨⟨c,l,(win (we u) c l).mpr e,e⟩,fun z lz o => ?_⟩
    exact ⟨(floorBound hs hm (fun x g => chain (we u) (h.2 x g)) z lz).2
      (fun x g => ltr u (h.2 x g)) (upper z lz o), (win (we u) z lz).mp o⟩
  · intro u
    have v := win (weak.mpr (Or.inr u.symm))
    rw [u, halves] at f
    exact ⟨⟨c,l,(v c l).mpr e,i,e⟩,⟨d,ld,(v d ld).mpr f,ni,t,f⟩,fun z lz => (v z lz).mp⟩
  · intro u
    have cheaper : loss ⟨ps,w⟩ d < D w m := by
      have g := (addLt (half (D w m))).mpr u
      rwa [halves, ac, ← f] at g
    have all (z : Cuts) (lz : z.length+1 = ps.length+m) (o : Optimal ⟨ps,w⟩ z) :
        ¬Isolates ps.length z ∧ loss ⟨ps,w⟩ z < D w m := by
      have g := rlt (o d (by omega)) cheaper
      exact ⟨fun j => irr _ (ltr g (iso z lz j)),g⟩
    obtain ⟨z,lz,o⟩ := existsBest hs c.length (by change ps.length+1 ≤ c.length; omega)
    exact ⟨⟨z,by omega,o,(all z (by omega) o).2⟩,all⟩

#print axioms exactThreshold
end Prefix
