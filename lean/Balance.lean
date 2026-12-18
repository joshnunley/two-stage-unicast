import SinkLayers

/-! Adding the source and sink charges once for each copy of each demand. -/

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

def gap (x : S → T → ℝ) (m : S → R → ℝ) (n : R → T → ℝ) :=
  (∑ s, ∑ t, x s t) + (∑ s, ∑ r, m s r) - H (joint W.row) + ∑ t, W.penalty n t

theorem split_gap (x : S → T → ℝ) (m : S → R → ℝ) (n : R → T → ℝ) :
    W.gap x m n = TC W.row + (∑ s, W.deficit x m s) + ∑ t, W.penalty n t := by
  simp only [gap,TC,deficit,sum_sub_distrib,sum_add_distrib]
  ring

theorem balance (x : S → T → ℝ) (d : S → T → ℕ) (p : S → R → ℕ) (u : S → ℕ) :
    (∑ s, W.left x d p u s) + (∑ t, ∑ s, ∑ i ∈ range (d s t), W.residue p u s t i) =
      TwoStage.natCost d x := by
  rw [sum_comm (s := univ) (t := univ) (f := fun t s =>
    ∑ i ∈ range (d s t), W.residue p u s t i), ← sum_add_distrib]
  unfold TwoStage.natCost TwoStage.cost left
  apply sum_congr rfl
  intro s _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [sum_sub_distrib,sub_add_cancel,sum_const,card_range,nsmul_eq_mul]

variable [Nonempty Ω]

theorem gap_pos (hx : ∀ s t, H (W.cell s t) ≤ x s t)
    (ha : W.First m a) (hb : W.Second n b) : 0 ≤ W.gap x m n := by
  rw [split_gap]
  exact add_nonneg (add_nonneg (tc_pos _) (sum_nonneg fun s _ => W.deficit_pos hx ha s))
    (sum_nonneg fun t _ => W.penalty_pos hb t)

theorem inequality (hx : ∀ s t, H (W.cell s t) ≤ x s t)
    (ha : W.First m a) (hb : W.Second n b)
    (h : TwoStage.Prices d p q) (h' : ∀ s t, d s t ≤ u s + v t) :
    TwoStage.natCost d x ≤ TwoStage.natCost p a + TwoStage.natCost q b +
      ((∑ s, (u s : ℝ)) + ∑ t, (v t : ℝ)) * W.gap x m n := by
  rw [← W.balance x d p u, W.split_gap]
  refine (add_le_add (sum_le_sum fun s _ => W.source_total hx ha h' s (p := p))
    (sum_le_sum fun t _ => W.sink_total hb h h' t)).trans ?_
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, TwoStage.natCost, TwoStage.cost]
  rw [sum_comm (f := fun t r => (q r t : ℝ) * b r t)]
  exact le_of_eq (by ring)

end Diagram
end Information

#print axioms Information.Diagram.split_gap
#print axioms Information.Diagram.balance
#print axioms Information.Diagram.gap_pos
#print axioms Information.Diagram.inequality
