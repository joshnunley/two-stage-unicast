import Rectangles
import Reindex

/-! The final list entry pads each row. All unused symbols are stored literally. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
variable {m : ℕ} {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}

abbrev Tables (X : S → T → Type) := Rectangles.Lists (fun s => ∀ t, X s t)

def works (C : Attempt X A B) := Wins X A B C

abbrev Valid (C : Attempt X A B) (m : ℕ) :=
  {v : Tables X m // Rectangles.Good (works C) v}

def extendRows (hm : 1 ≤ m) (v : Tables X m) : Samples X :=
  fun s i => v s ⟨min i (m-1), by omega⟩

def filler (hm : 1 ≤ m) (v : Tables X m) : Inputs X :=
  fun s => v s ⟨m-1,by omega⟩

def rest (d : S → T → ℕ) (m : ℕ) (s : S) (t : T) := m - d s t

def leftover (d : S → T → ℕ) (v : Tables X m) : Copies X (rest d m) :=
  fun s t i => v s ⟨d s t + i, by have := i.isLt; unfold rest at this; omega⟩ t

theorem tail_equal {v v' : Tables X m} (h : leftover d v = leftover d v')
    (s : S) (t : T) (i : Fin m) (hi : d s t ≤ i) : v s i t = v' s i t := by
  let j : Fin (rest d m s t) := ⟨i.val - d s t,by unfold rest; omega⟩
  have e := congrArg (fun z => z s t j) h
  simpa [leftover, j, Nat.add_sub_of_le hi] using e

variable (C : Attempt X A B)

theorem aligned (hm : 1 ≤ m) (v : Valid C m) (t : T) (j : ℕ) :
    Wins X A B C (alignRows (filler hm v.val) d (extendRows hm v.val) t j) := by
  let k : S → Fin m := fun s =>
    ⟨if j < d s t then min (d s t - 1 - j) (m-1) else m-1, by split <;> omega⟩
  have e : alignRows (filler hm v.val) d (extendRows hm v.val) t j =
      fun s => v.val s (k s) := by
    funext s
    by_cases hs : j < d s t <;> simp [alignRows, hs, extendRows, filler, k]
  rw [e]
  exact v.property k

def store (hm : 1 ≤ m) (d : S → T → ℕ) (p : S → R → ℕ) (q : R → T → ℕ)
    (v : Valid C m) :=
  (leftover d v.val, record C (filler hm v.val) d p q (extendRows hm v.val))

theorem store_injective (hm : 1 ≤ m) (hd : ∀ s t, d s t < m) (h : Prices d p q) :
    Function.Injective (store C hm d p q) := by
  intro v v' e
  obtain ⟨et,er⟩ := Prod.mk.inj e
  have ef : filler hm v.val = filler hm v'.val := by
    funext s t
    exact tail_equal et s t ⟨m-1,by omega⟩ (by have := hd s t; simp; omega)
  rw [← ef] at er
  have hw : ∀ t j, Wins X A B C
      (alignRows (filler hm v.val) d (extendRows hm v'.val) t j) := by
    rw [ef]
    exact aligned C hm v'
  apply Subtype.ext
  funext s i t
  by_cases hi : d s t ≤ i.val
  · exact tail_equal et s t i hi
  · have eq := readBack C _ h er (aligned C hm v) hw s t i.val (by omega)
    simpa [extendRows, min_eq_left (show i.val ≤ m-1 by omega)] using eq

end TwoStage

#print axioms TwoStage.tail_equal
#print axioms TwoStage.aligned
#print axioms TwoStage.store_injective
