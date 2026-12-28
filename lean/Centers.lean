import Threshold

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {a b c d : F}

/-- Every cut vector realizes its computed cost with real or rational
centers. The equality case in the lower bound forces singleton centers. -/
theorem realize {s : Law F} (hs : s.Positive) (a : F) (c : Cuts) :
    ∃ xs, Assigned s a c xs (loss s c) := by
  have center (u : Block F) (g : 0 < u.mass) (b : F) :
      atCenter u (u.mean + b + -b) = u.err := by
    apply (atMean g _).mpr
    rw [aa, an, az]
  induction c generalizing s a with
  | nil =>
    let u := last s.w s.ps
    have q := Assigned.stop (s := s) (a := a) (u.mean + a)
    rw [center _ (lastGood hs).1.1] at q
    exact ⟨_,q⟩
  | cons k c ih =>
    obtain ⟨xs,t⟩ := ih (skipPos hs (k+1)) (a + N (k+1))
    have q := Assigned.step (s := s) (a := a) (k := k) ((front s k).mean+a) t
    rw [center _ (frontGood hs k).1.1] at q
    exact ⟨_,q⟩

theorem assignedLower {s : Law F} {a v : F} {c : Cuts} {xs : List F}
    (hs : s.Positive) (asgn : Assigned s a c xs v) :
    loss s c ≤ v ∧ (v = loss s c → ∀ r, Isolates r c → Fixed a r xs) := by
  induction asgn with
  | stop x =>
    refine ⟨atLeast (lastGood hs).1.1 _,fun _ r i => ?_⟩
    cases r with
    | zero => trivial
    | succ => contradiction
  | @step s a k c xs v x t ih =>
    have g := (frontGood hs k).1.1
    have h := atLeast g (x + -a)
    have b := ih (skipPos hs (k+1))
    refine ⟨plus h b.1,fun e r i => ?_⟩
    cases r with
    | zero => trivial
    | succ r =>
      have eq₁ : atCenter (front s k) (x + -a) = (front s k).err := by
        apply anti _ h
        apply flip
        intro u
        have j := ltr ((addLt (loss (skip s (k+1)) c)).mpr u)
          (plusL b.1 (atCenter (front s k) (x + -a)))
        rw [ac, ac v, e, loss] at j
        exact irr _ j
      rw [eq₁, loss] at e
      have eq₂ := cancelAdd e
      have z := (atMean g _).mp eq₁
      obtain ⟨rfl,i⟩ := i
      have rest := b.2 eq₂ r i
      rw [n1] at rest
      exact ⟨(subZero x a).mp z,rest⟩

theorem bestAtMeans {s : Law F} (hs : s.Positive) {c : Cuts} {n : Nat}
    (len : c.length+1 = n) (opt : Optimal s c) :
    ∃ xs, BestAssignment s n c xs (loss s c) := by
  obtain ⟨xs,t⟩ := realize hs 1 c
  exact ⟨xs,len,t,fun d ys u l q => chain (opt d (by omega)) (assignedLower hs q).1⟩

theorem bestCuts {s : Law F} (hs : s.Positive) {n : Nat} {c : Cuts} {xs : List F} {v : F}
    (h : BestAssignment s n c xs v) :
    Optimal s c ∧ v = loss s c ∧ ∀ r, Isolates r c → Fixed 1 r xs := by
  have t := assignedLower hs h.2.1
  have u (d : Cuts) (l : d.length = c.length) : v ≤ loss s d := by
    obtain ⟨ys,m⟩ := realize hs 1 d
    exact h.2.2 d ys _ (by rw [l, h.1]) m
  have e := anti (u c rfl) t.1
  exact ⟨fun d l => chain t.1 (u d l),e,t.2 e⟩

/-- Stronger than needed for permutations. It suffices for all prefix
weights to be at least twice the first tail weight. -/
theorem heavyPrices {u : F} (hu : 0 < u) (ps : List F) (g : ∀ p ∈ ps, u ≤ p)
    {m : Nat} (hm : 3 ≤ m) :
    ∀ x ∈ prices (half u) ps, half (D (half u) m) < x := by
  induction ps with
  | nil => simp [prices]
  | cons p ps ih =>
    intro x mem
    rw [prices, List.mem_cons] at mem
    have rest : ∀ q ∈ ps, u ≤ q := fun q e => g q (List.mem_cons_of_mem _ e)
    rcases mem with rfl | mem
    · have q : half u ≤ head ⟨ps,half u⟩ := by
        cases ps with
        | nil => exact refl _
        | cons a as => exact chain (we (smaller hu)) (rest _ List.mem_cons_self)
      apply ltr _ (priceMono hu (hp hu) (g _ List.mem_cons_self) q)
      apply rlt (halfBound (hp hu) hm)
      rw [tailPrice (hp hu), tailPrice hu, mc, mc u]
      exact (mulLt (fp (by decide) (by decide))).mpr (smaller hu)
    · exact ih rest x mem

theorem conjecture15 : Conjecture15 F := by
  intro k n ps hk hn perm
  let u := dyad (1:F) (k-1)
  let w := half u
  have hw : dyad (1:F) k = w := by
    change dyad (1:F) k = dyad 1 (k-1+1)
    rw [Nat.sub_add_cancel (by omega)]
  rw [hw]
  have hu : 0 < u := dyPos pos _
  have len : ps.length = k-1 := by
    simpa [permuted] using perm.length_eq
  have g : ∀ p ∈ ps, u ≤ p := by
    intro p mem
    have r := perm.mem_iff.mp mem
    simp only [permuted, List.mem_map, List.mem_range] at r
    obtain ⟨j,hj,rfl⟩ := r
    exact dyLe pos (by omega)
  let s : Law F := ⟨ps,w⟩
  have hs : s.Positive := ⟨fun p mem => ltr hu (g p mem),hp hu⟩
  let m := n - ps.length
  have hm : 3 ≤ m := by unfold m; omega
  have eq : n = ps.length + m := by unfold m; omega
  have l : 1 ≤ ps.length := by omega
  obtain ⟨H,t⟩ := leastPrice (w := w) l
  have high := heavyPrices hu ps g hm H t.1
  have row := (exactThreshold s m H hs l hm t).2.2.1 high
  obtain ⟨c,lc,o,_⟩ := row.1
  have size : c.length+1 = n := lc.trans eq.symm
  obtain ⟨xs,b⟩ := bestAtMeans hs size o
  refine ⟨⟨c,xs,_,b⟩,fun d ys v z => ?_⟩
  have good := bestCuts hs z
  have ld := z.1.trans eq
  have win := row.2 d ld good.1
  have i := (isolatedLower hs.2 ps hm d ld win.1).2 (weak.mpr (.inr win.2))
  rw [show n-3 = ps.length+(m-3) by omega]
  exact good.2.2 _ i

#print axioms square
#print axioms putSquare
#print axioms bestCuts
#print axioms conjecture15
end Prefix
