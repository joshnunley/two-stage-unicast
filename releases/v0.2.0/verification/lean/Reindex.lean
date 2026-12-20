import Layers

/-! Every nonnegative integral test on paths gives an injection of products of alphabets. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}

variable {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}
variable (C : Attempt X A B) (base : Inputs X)

/-- Copy i of each source row, padded beyond the last copy of a coordinate. -/
def row (w : Copies X d) (s : S) (i : ℕ) (t : T) : X s t :=
  if h : i < d s t then w s t ⟨i,h⟩ else base s t

/-- To read copy j from the end at t, align a possibly different row number at each s. -/
def alignRows (d : S → T → ℕ) (w : Samples X) (t : T) (j : ℕ) : Inputs X :=
  fun s => if j < d s t then w s (d s t - 1 - j) else base s

def atSink (x : Inputs X) (t : T) (r : R) : B r t :=
  C.relay r t (fun s => C.send s r (x s))

def record (d : S → T → ℕ) (p : S → R → ℕ) (q : R → T → ℕ) (w : Samples X) :
    Copies A p × Copies B q :=
  (fun s r i => C.send s r (w s i),
   fun r t j => atSink C (alignRows base d w t j) t r)

/-- A relay output that is missing from the record has all required inputs available. -/
theorem recover (h : Prices d p q) {w w' : Samples X}
    (e : record C base d p q w = record C base d p q w') (t : T) (j : ℕ) :
    atSink C (alignRows base d w t j) t = atSink C (alignRows base d w' t j) t := by
  funext r
  by_cases hj : j < q r t
  · exact congrArg (fun z => z.2 r t ⟨j,hj⟩) e
  apply congrArg (C.relay r t)
  funext s
  by_cases hs : j < d s t
  · have hp : d s t - 1 - j < p s r := by have := h s r t; omega
    simp only [alignRows, if_pos hs]
    exact congrArg (fun z => z.1 s r ⟨_,hp⟩) e
  · simp only [alignRows, if_neg hs]

theorem readBack (h : Prices d p q) {w w' : Samples X}
    (e : record C base d p q w = record C base d p q w')
    (hw : ∀ t j, Wins X A B C (alignRows base d w t j))
    (hw' : ∀ t j, Wins X A B C (alignRows base d w' t j))
    (s : S) (t : T) (i : ℕ) (hi : i < d s t) :
    w s i t = w' s i t := by
  let j := d s t - 1 - i
  have hj : j < d s t := by unfold j; omega
  have he : d s t - 1 - j = i := by unfold j; omega
  have hh := congrArg (C.read t) (recover C base h e t j)
  have eq := (hw t j t).symm.trans (hh.trans (hw' t j t))
  simpa only [alignRows, if_pos hj, he] using congrFun eq s

theorem inject (C : Code X A B) (base : Inputs X) (h : Prices d p q) :
    Function.Injective (fun w : Copies X d => record C.toAttempt base d p q (row base w)) := by
  intro w w' e
  funext s t i
  have hh := readBack C.toAttempt base h e
    (fun _ _ => C.correct _) (fun _ _ => C.correct _) s t i.val i.isLt
  simpa only [row, dif_pos i.isLt] using hh

end TwoStage

#print axioms TwoStage.recover
#print axioms TwoStage.readBack
#print axioms TwoStage.inject
