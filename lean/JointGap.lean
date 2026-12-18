import Augment

/-! The loss budget using joint entropy of all channel outputs and messages.
    This form allows dependence between outputs at different receivers. -/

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

def jointGap (x : S → T → ℝ) (m : S → R → ℝ) (n : R → T → ℝ) :=
  (∑ s, ∑ t, x s t) + (∑ s, ∑ r, m s r) + (∑ t, ∑ r, n r t) -
    H (joint W.output ⊓ joint W.row)

theorem to_joint (x : S → T → ℝ) (m : S → R → ℝ) (n : R → T → ℝ) :
    W.gap x m n ≤ W.jointGap x m n := by
  have hh := upper W.output (joint W.row)
  rw [given] at hh
  simp only [gap, penalty, jointGap, sum_sub_distrib]
  linarith

variable [Nonempty Ω]
open TwoStage

theorem joint_routing (hx : ∀ s t, H (W.cell s t) ≤ x s t)
    (ha : W.First m a) (hb : W.Second n b) :
    Nonempty (PartialRouting x a b (W.jointGap x m n)) := by
  obtain ⟨P⟩ := W.partial_routing hx ha hb
  exact ⟨{ P with
    sender := fun s => (P.sender s).trans (W.to_joint x m n)
    receiver := fun t => (P.receiver t).trans (W.to_joint x m n) }⟩

end Diagram
end Information

#print axioms Information.Diagram.to_joint
#print axioms Information.Diagram.joint_routing
