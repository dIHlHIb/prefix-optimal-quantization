import Tail

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {a b c d : F}

theorem isolatedHit {w : F} (hw : 0 < w) (ps : List F) {m : Nat} (hm : 2 ≤ m) :
    ∃ c : Cuts, c.length+1 = ps.length+m ∧ Isolates ps.length c ∧
      loss ⟨ps,w⟩ c = D w m := by
  induction ps with
  | nil =>
    obtain ⟨c,l,e⟩ := tailHit hw hm
    exact ⟨c, by simpa, trivial, e⟩
  | cons p ps ih =>
    obtain ⟨c,l,i,e⟩ := ih
    exact ⟨0::c, by simp; omega, ⟨rfl,i⟩, by rw [peel]; exact e⟩

theorem isolatedLower {w : F} (hw : 0 < w) (ps : List F) {m : Nat} (hm : 3 ≤ m)
    (c : Cuts) (l : c.length+1 = ps.length+m) (i : Isolates ps.length c) :
    D w m ≤ loss ⟨ps,w⟩ c ∧
    (loss ⟨ps,w⟩ c ≤ D w m → Isolates (ps.length+(m-3)) c) := by
  induction ps generalizing c with
  | nil =>
    simp only [List.length_nil, Nat.zero_add] at l ⊢
    exact ⟨tailLower hw (by omega) c l, tailFixed hw hm c l⟩
  | cons p ps ih =>
    cases c with
    | nil => exact False.elim i
    | cons k c =>
      obtain ⟨rfl,i⟩ := i
      simp only [List.length_cons] at l
      rw [peel, List.length_cons, Nat.succ_add]
      have r := ih c (by omega) i
      exact ⟨r.1, fun h => ⟨rfl, r.2 h⟩⟩

private theorem finiteChoice (f : Cuts → F) (l : Nat)
    (h : ∀ k : Nat, ∃ c : Cuts, c.length = l ∧
      ∀ d : Cuts, d.length = l → f (k::c) ≤ f (k::d)) (r : Nat) :
    ∃ c : Cuts, c.length = l+1 ∧ ∀ k, k ≤ r →
      ∀ d : Cuts, d.length = l → f c ≤ f (k::d) := by
  induction r with
  | zero =>
    obtain ⟨c,len,b⟩ := h 0
    exact ⟨0::c, by simp [len], fun k g => by rw [show k = 0 by omega]; exact b⟩
  | succ r ih =>
    obtain ⟨c,len,b⟩ := ih
    obtain ⟨d,ld,t⟩ := h (r+1)
    by_cases u : f c < f ((r+1)::d)
    · refine ⟨c,len,fun k g e le => ?_⟩
      by_cases p : k ≤ r
      · exact b k p e le
      · rw [show k = r+1 by omega]; exact chain (we u) (t e le)
    · refine ⟨(r+1)::d, by simp [ld],fun k g e le => ?_⟩
      by_cases p : k ≤ r
      · exact chain (flip u) (b k p e le)
      · rw [show k = r+1 by omega]; exact t e le

private theorem skipLength (s : Law F) (k : Nat) : (skip s k).ps.length ≤ s.ps.length := by
  induction k generalizing s with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    apply Nat.le_trans (ih (next s))
    obtain ⟨_|⟨p,ps⟩,w⟩ := s <;> simp [next]

/-- Any first block reaching four sites into the tail costs more than
one needs for the entire partition. This gives a finite search *proof*,
without enumerating the prefix weights or putting a bound on the inputs. -/
private theorem tooLong {s : Law F} (hs : s.Positive) (k : Nat)
    (hk : s.ps.length + 3 ≤ k) : D s.w 2 ≤ (front s k).err := by
  obtain ⟨ps,w⟩ := s
  induction ps generalizing k with
  | nil =>
    apply chain _ (truncate hs hk)
    change D w 2 ≤ (front (tail w) 3).err
    rw [Dtwo, fourSites hs.2, row]
    exact we ((mulLt hs.2).mpr (flt (by decide) (by decide) (by decide)))
  | cons p ps ih =>
    simp only [List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      have g := (frontGood (nextPos hs) k).1
      apply chain (ih k (nextPos hs) (by change ps.length+3 ≤ k; omega))
      rw [front, put]
      simp only
      rw [ac]
      exact rise _ (nn (we (pricePos (headPos hs) g.1)) (sqNN _))

/-- Existence is internal, including in the low-price regime. -/
theorem existsBest {s : Law F} (hs : s.Positive) (l : Nat) (big : s.ps.length+1 ≤ l) :
    ∃ c : Cuts, c.length = l ∧ Optimal s c := by
  induction l generalizing s with
  | zero => omega
  | succ l ih =>
    obtain ⟨ps,w⟩ := s
    cases ps with
    | nil =>
      obtain ⟨c,len,e⟩ := tailHit hs.2 (show 2 ≤ l+1+1 by omega)
      refine ⟨c, by omega, fun d ld => ?_⟩
      change loss (tail w) c ≤ _
      rw [e]
      exact tailLower hs.2 (by omega) d (by omega)
    | cons p ps =>
      let t : Law F := ⟨p::ps,w⟩
      change (p::ps).length+1 ≤ l+1 at big
      rw [List.length_cons] at big
      have localMin : ∀ k : Nat, ∃ c : Cuts, c.length = l ∧
          ∀ d : Cuts, d.length = l → loss t (k::c) ≤ loss t (k::d) := by
        intro k
        have le : (skip t (k+1)).ps.length ≤ ps.length := skipLength ⟨ps,w⟩ k
        obtain ⟨c,len,b⟩ := ih (skipPos hs (k+1)) (by
          change (skip t (k+1)).ps.length + 1 ≤ l; omega)
        exact ⟨c,len,fun d ld => plusR _ (b d (by omega))⟩
      obtain ⟨c,len,b⟩ := finiteChoice (loss t) l localMin (ps.length+3)
      have small : loss t c ≤ D w 2 := by
        obtain ⟨d,ld,_,e⟩ := isolatedHit hs.2 ps (show 2 ≤ l+1-ps.length by omega)
        have g := b 0 (by omega) d (by omega)
        rw [peel] at g
        change loss t c ≤ loss ⟨ps,w⟩ d at g
        rw [e] at g
        exact chain g (Dle hs.2 (by omega))
      refine ⟨c,len,fun d ld => ?_⟩
      cases d with
      | nil => simp [len] at ld
      | cons k d =>
        rw [List.length_cons] at ld
        by_cases hk : k ≤ ps.length+3
        · exact b k hk d (by omega)
        · apply chain small
          apply chain (tooLong hs k (by change (p::ps).length + 3 ≤ k; simp; omega))
          exact we (inc _ (lossPos (skipPos hs _) d))

end Prefix
