import Slices

/-! Cells and channel outputs under the law of successful inputs.
    We require decoding. No channel independence is assumed under this law. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type}
variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]

structure Diagram (Ω S R T : Type) [Fintype S] [Fintype R] [Fintype T] where
  cell : S → T → Setoid Ω
  first : S → R → Setoid Ω
  second : R → T → Setoid Ω
  decode : ∀ s t, joint (fun r => second r t) ≤ cell s t

namespace Diagram
variable (W : Diagram Ω S R T)
variable {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}
variable {u : S → ℕ} {v : T → ℕ}

def input (s : S) : Setoid Ω := joint (W.cell s)

def row (s : S) : Setoid Ω := joint (W.first s) ⊓ W.input s

def received (r : R) : Setoid Ω := joint (fun s => W.first s r)

def output (t : T) : Setoid Ω := joint (fun r => W.second r t)

def known (p : S → R → ℕ) (s : S) (i : ℕ) : Setoid Ω := mask (W.first s) (p s) i

def side (p : S → R → ℕ) (u : S → ℕ) (s : S) (i : ℕ) : Setoid Ω :=
  W.known p s i ⊓ (if i < u s then others W.row s else ⊤)

def observed (d : S → T → ℕ) (p : S → R → ℕ) (t : T) (j : ℕ) (s : S) : Setoid Ω :=
  if j < d s t then W.known p s (d s t - 1 - j) else W.row s

def target (d : S → T → ℕ) (t : T) (j : ℕ) (s : S) : Setoid Ω :=
  if j < d s t then W.cell s t else ⊤

theorem row_first (s : S) (r : R) : W.row s ≤ W.first s r :=
  inf_le_left.trans (joint_le _ r)

theorem row_known (p : S → R → ℕ) (s : S) (i : ℕ) : W.row s ≤ W.known p s i :=
  le_mask fun r _ => W.row_first s r

theorem row_observed (s : S) (t : T) (j : ℕ) : W.row s ≤ W.observed d p t j s := by
  unfold observed
  split
  · apply row_known
  · exact le_rfl

theorem row_target (s : S) (t : T) (j : ℕ) : W.row s ≤ W.target d t j s := by
  unfold target
  split
  · exact inf_le_right.trans (joint_le _ _)
  · exact le_top

theorem within (h : TwoStage.Prices d p q) (t : T) (j : ℕ) (r : R) (hj : ¬ j < q r t) :
    joint (W.observed d p t j) ≤ W.received r := by
  apply le_joint
  intro s
  apply (joint_le _ s).trans
  unfold observed
  split
  · have := h s r t
    exact mask_le _ _ (by omega)
  · exact W.row_first s r

end Diagram
end Information

#print axioms Information.Diagram.row_first
#print axioms Information.Diagram.row_known
#print axioms Information.Diagram.row_observed
#print axioms Information.Diagram.row_target
#print axioms Information.Diagram.within
