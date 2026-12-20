import SourceLayers

/-! At the sink, reverse each price interval. Above the sink threshold every
    active source already conditions on the other rows. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type}
variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]
namespace Diagram
variable (W : Diagram Ω S R T)
variable {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}
variable {u : S → ℕ} {v : T → ℕ}
variable [Fintype Ω]
variable {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}
variable {m : S → R → ℝ} {n : R → T → ℝ}

variable [Nonempty Ω]

theorem decode_cost (hb : W.Second n b) (h : TwoStage.Prices d p q) (t : T) (j : ℕ) :
    given (joint (W.target d t j)) (joint (W.observed d p t j)) ≤
      layer (fun r => q r t) (fun r => b r t) j + W.penalty n t := by
  have hy : W.output t ≤ joint (W.target d t j) := by
    apply le_joint
    intro s
    unfold target
    split
    · exact W.decode s t
    · exact le_top
  have hl : joint W.row ≤ joint (W.observed d p t j) :=
    le_joint fun s => (joint_le _ s).trans (W.row_observed s t j)
  have hz : joint W.row ≤ joint (W.target d t j) :=
    le_joint fun s => (joint_le _ s).trans (W.row_target s t j)
  unfold penalty
  linarith [capture hy hl hz, W.second_cost hb h t j]

def reversed (d : S → T → ℕ) (p : S → R → ℕ) (u : S → ℕ) (t : T) (j : ℕ) (s : S) :=
  if j < d s t then W.residue p u s t (d s t - 1 - j) else 0

omit [Nonempty Ω] in
theorem cheap (d : S → T → ℕ) (p : S → R → ℕ) (u : S → ℕ) (t : T) (j : ℕ) (s : S) :
    W.reversed d p u t j s ≤ given (W.target d t j s) (W.observed d p t j s) := by
  unfold reversed target observed
  by_cases hj : j < d s t
  · simp only [if_pos hj]
    exact drop _ inf_le_left
  · rw [if_neg hj]
    exact positive_given _ _

def condition (d : S → T → ℕ) (p : S → R → ℕ) (u : S → ℕ) (t : T) (j : ℕ) (s : S) : Setoid Ω :=
  if j < d s t then W.side p u s (d s t - 1 - j) else ⊥

omit [Nonempty Ω] in
theorem adjusted (d : S → T → ℕ) (p : S → R → ℕ) (u : S → ℕ) (t : T) (j : ℕ) (s : S) :
    W.reversed d p u t j s ≤ given (W.target d t j s) (W.condition d p u t j s) := by
  unfold reversed target condition
  by_cases hj : j < d s t
  · simp only [if_pos hj]
    exact le_rfl
  · rw [if_neg hj]
    exact positive_given _ _

omit [Nonempty Ω] in
theorem high (h : ∀ s t, d s t ≤ u s + v t) (t : T) {j : ℕ} (hj : v t ≤ j) :
    (∑ s, W.reversed d p u t j s) ≤ given (joint (W.target d t j)) (joint (W.observed d p t j)) := by
  have ho (s z : S) (hz : s ≠ z) : W.condition d p u t j s ≤ W.row z := by
    unfold condition side
    split
    · have := h s t
      rw [if_pos (by omega : d s t - 1 - j < u s)]
      exact inf_le_right.trans (other_le _ hz)
    · exact bot_le
  refine (sum_le_sum (fun s _ => W.adjusted d p u t j s)).trans (lower _ _ _ ?_ ?_)
  · intro s
    apply le_joint
    intro z
    by_cases he : s = z
    · subst z
      unfold condition observed
      split
      · exact inf_le_left
      · exact bot_le
    · exact (ho s z he).trans (W.row_observed _ _ _)
  · exact fun s z he => (ho s z he).trans (W.row_target _ _ _)

theorem sink_layer (hb : W.Second n b) (h : TwoStage.Prices d p q) (h' : ∀ s t, d s t ≤ u s + v t)
    (t : T) (j : ℕ) :
    (∑ s, W.reversed d p u t j s) ≤ layer (fun r => q r t) (fun r => b r t) j +
      W.penalty n t + if j < v t then TC W.row else 0 := by
  by_cases hj : j < v t
  · rw [if_pos hj]
    refine (sum_le_sum fun s _ => W.cheap d p u t j s).trans ?_
    exact (conditional_cost (fun s => W.row_target s t j) (fun s => W.row_observed s t j)).trans
      (add_le_add (W.decode_cost hb h t j) le_rfl)
  · rw [if_neg hj,add_zero]
    exact (W.high h' t (le_of_not_gt hj)).trans (W.decode_cost hb h t j)

theorem sink_total (hb : W.Second n b)
    (h : TwoStage.Prices d p q) (h' : ∀ s t, d s t ≤ u s + v t) (t : T) :
    (∑ s, ∑ i ∈ range (d s t), W.residue p u s t i) ≤
    (∑ r, (q r t : ℝ) * b r t) +
    ((∑ s, (u s : ℝ)) + ∑ z, (v z : ℝ)) * W.penalty n t + (v t : ℝ) * TC W.row := by
  let k := (∑ s, u s) + v t
  have hk (s : S) : d s t ≤ k :=
    (h' s t).trans (Nat.add_le_add_right (one_le_total u s) _)
  have hh := sum_le_sum (s := range k) (fun j _ => W.sink_layer hb h h' t j)
  rw [sum_comm, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hh
  have he (s : S) : (∑ j ∈ range k, W.reversed d p u t j s) =
      ∑ i ∈ range (d s t), W.residue p u s t i := by
    unfold reversed
    rw [pad_sum _ (hk s), sum_range_reflect]
  simp_rw [he] at hh
  refine hh.trans (add_le_add (add_le_add
    (layer_cost (fun r => hb.positive r t) (fun r => q r t) k)
    (mul_le_mul_of_nonneg_right ?_ (W.penalty_pos hb t))) (pad_le _ _ (tc_pos _)))
  unfold k
  exact_mod_cast Nat.add_le_add_left (one_le_total v t) _

end Diagram
end Information

#print axioms Information.Diagram.decode_cost
#print axioms Information.Diagram.cheap
#print axioms Information.Diagram.adjusted
#print axioms Information.Diagram.high
#print axioms Information.Diagram.sink_layer
#print axioms Information.Diagram.sink_total
