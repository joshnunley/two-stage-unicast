import Diagram

/-! Conditional entropy allowances for channel outputs. On each link
    m or n can be the entropy of the output given the channel input,
    and the budget can be their mutual information. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type}
variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]
variable {I : Type} [Fintype I]

def layer (p : I → ℕ) (a : I → ℝ) (i : ℕ) :=
  ∑ r, if i < p r then a r else 0

theorem layer_cost {a : I → ℝ} (ha : ∀ r, 0 ≤ a r) (p : I → ℕ) (k : ℕ) :
    (∑ i ∈ range k, layer p a i) ≤ ∑ r, (p r : ℝ) * a r := by
  unfold layer
  rw [sum_comm]
  exact sum_le_sum fun r _ => pad_le _ _ (ha r)

variable [Fintype Ω]

theorem determined {a b : Setoid Ω} (h : b ≤ a) : given a b = 0 := by
  rw [given,inf_eq_right.mpr h,sub_self]

theorem capture {z l y v : Setoid Ω} (hy : y ≤ z) (hl : v ≤ l) (hz : v ≤ z) :
    given z l ≤ given y l - given y v := by
  have hh := chain y z l
  rw [inf_eq_left.mpr hy] at hh
  linarith [drop y (le_inf hz hl)]

namespace Diagram
variable (W : Diagram Ω S R T)
variable {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}
variable {u : S → ℕ} {v : T → ℕ}
variable {m : S → R → ℝ} {n : R → T → ℝ}
variable {a : S → R → ℝ} {b : R → T → ℝ}

structure First (m a : S → R → ℝ) : Prop where
  noise : ∀ s r, given (W.first s r) (W.input s) ≤ m s r
  cost : ∀ s r, H (W.first s r) ≤ a s r + m s r
  positive : ∀ s r, 0 ≤ a s r

structure Second (n b : R → T → ℝ) : Prop where
  noise : ∀ r t, given (W.second r t) (W.received r) ≤ n r t
  cost : ∀ r t, H (W.second r t) ≤ b r t + n r t
  positive : ∀ r t, 0 ≤ b r t

def penalty (n : R → T → ℝ) (t : T) :=
  (∑ r, n r t) - given (W.output t) (joint W.row)

theorem penalty_pos (hb : W.Second n b) (t : T) :
    0 ≤ W.penalty n t := by
  apply sub_nonneg.mpr
  apply (upper _ _).trans
  refine sum_le_sum fun r _ => (drop _ ?_).trans (hb.noise r t)
  exact le_joint fun s => (joint_le W.row s).trans (W.row_first s r)

variable [Nonempty Ω]

theorem first_cost (ha : W.First m a) (p : S → R → ℕ) (u : S → ℕ) (s : S) (i : ℕ) :
    given (joint (W.first s)) (W.input s ⊓ W.side p u s i) + H (W.known p s i) ≤
      layer (p s) (a s) i + ∑ r, m s r := by
  refine (add_le_add (upper _ _) (subadd (fun r =>
    if i < p s r then W.first s r else ⊤))).trans ?_
  rw [layer, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro r _
  by_cases hi : i < p s r
  · have hh : W.input s ⊓ W.side p u s i ≤ W.first s r :=
      inf_le_right.trans (inf_le_left.trans (mask_le _ _ hi))
    rw [determined hh,if_pos hi,if_pos hi,zero_add]
    exact ha.cost s r
  · rw [if_neg hi,if_neg hi,trivial_info,add_zero,zero_add]
    exact (drop _ inf_le_left).trans (ha.noise s r)

theorem second_cost (hb : W.Second n b) (h : TwoStage.Prices d p q) (t : T) (j : ℕ) :
    given (W.output t) (joint (W.observed d p t j)) ≤
      layer (fun r => q r t) (fun r => b r t) j + ∑ r, n r t := by
  rw [layer, ← sum_add_distrib]
  refine (upper _ _).trans (sum_le_sum fun r _ => ?_)
  split
  · exact (at_most _ _).trans (hb.cost r t)
  · rw [zero_add]
    exact (drop _ (W.within h t j r ‹_›)).trans (hb.noise r t)

end Diagram
end Information

#print axioms Information.layer_cost
#print axioms Information.determined
#print axioms Information.capture
#print axioms Information.Diagram.penalty_pos
#print axioms Information.Diagram.first_cost
#print axioms Information.Diagram.second_cost
