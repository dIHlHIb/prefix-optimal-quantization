import Short

namespace Prefix
open Scalar
variable {F : Type} [Scalar F] {a b c d : F}

theorem halfBound {w : F} (hw : 0 < w) {m : Nat} (hm : 3 ≤ m) :
    half (D w m) ≤ price w (half w) := by
  rw [← Dstep, tailPrice hw, ← Dfour]
  exact Dle hw (by omega)

/-- Induct first on the number of cells. Within one step induct on
the number of extra sites in the first cell. -/
theorem tailLower {w : F} (hw : 0 < w) {m : Nat} (hm : 2 ≤ m)
    (c : Cuts) (len : c.length + 1 = m) : D w m ≤ loss (tail w) c := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+2 := ⟨m-2, by omega⟩
  induction r generalizing w c with
  | zero =>
    match c with
    | [] => simp at len
    | [k] => exact twoLower hw k
    | _::_::_ => simp at len
  | succ r ih =>
    cases c with
    | nil => simp at len
    | cons k c =>
      simp only [List.length_cons] at len
      induction k generalizing w with
      | zero =>
        rw [peel, Dstep, ← Dhalf]
        exact ih (hp hw) c (by omega) (by omega)
      | succ k ik =>
        have bound := ik (hp hw)
        rw [Dhalf] at bound
        apply chain _ (join (tailPos hw) k c)
        have e := plus (halfBound hw (m := r.succ+2) (by omega)) bound
        rw [halves] at e
        exact e

/-- Explicit attaining partition, with the final pair and the infinite cell. -/
theorem tailHit {w : F} (hw : 0 < w) {m : Nat} (hm : 2 ≤ m) :
    ∃ c : Cuts, c.length+1 = m ∧ loss (tail w) c = D w m := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+2 := ⟨m-2, by omega⟩
  induction r generalizing w with
  | zero => exact ⟨[1], rfl, twoHit hw⟩
  | succ r ih =>
    obtain ⟨c,l,e⟩ := ih (hp hw) (by omega)
    exact ⟨0::c, by simp [l], by rw [peel, Dstep, ← Dhalf]; exact e⟩

/-- At least the first m-3 tail sites are singletons at equality. -/
theorem tailFixed {w : F} (hw : 0 < w) {m : Nat} (hm : 3 ≤ m)
    (c : Cuts) (len : c.length + 1 = m) (e : loss (tail w) c ≤ D w m) :
    Isolates (m-3) c := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+3 := ⟨m-3, by omega⟩
  change Isolates r c
  induction r generalizing w c with
  | zero => trivial
  | succ r ih =>
    match c with
    | [] => simp at len
    | 0::c =>
      rw [peel, Dstep, ← Dhalf] at e
      exact ⟨rfl, ih (hp hw) c (by omega) (by simpa using len) e⟩
    | (k+1)::c =>
      have u : D w (r.succ+3) ≤ price w (half w) := by
        rw [tailPrice hw, ← Dfour]
        exact Dle hw (by omega)
      have t := inc (price w (half w)) (lossPos (tailPos (hp hw)) (k::c))
      exact (irr _ (rlt u (ltr t (chain (join (tailPos hw) k c) e)))).elim

end Prefix
