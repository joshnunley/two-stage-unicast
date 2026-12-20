import Endpoint

/-! Section 10, from the conditional entropy and likelihood premises.
No assertion about the laws of actual channels is hidden in this implication. -/
noncomputable section
open scoped Classical
open Finset Real TwoStage
namespace Information.Diagram
variable {Ω S R T : Type} [Fintype Ω] [Nonempty Ω] [Fintype S] [Fintype R] [Fintype T]
variable (W : Diagram Ω S R T)
variable {x : S → T → ℝ} {a m : S → R → ℝ} {b l : R → T → ℝ}
variable {n ρ D : ℝ}

/-- D is the sum of the single-coordinate conditional divergences.
The amounts m,l in the two budget premises are already on the block scale. -/
structure Conditioned (x : S → T → ℝ) (a m : S → R → ℝ) (b l : R → T → ℝ)
    (n ρ D : ℝ) : Prop where
  cells : ∀ s t, H (W.cell s t) ≤ (n • x) s t
  first : W.First m (n • a)
  second : W.Second l (n • b)
  identity : -log ρ = W.jointGap (n • x) m l + n * D

theorem channel_bound (hn : 0 < n) (hp : 0 < ρ) (hx : 0 ≤ x)
    (h : W.Conditioned x a m b l n ρ D) :
    ρ ≤ exp (-(n * (D + TwoStage.loss x a b))) := by
  obtain ⟨P⟩ := W.joint_routing h.cells h.first h.second
  have hg := (W.gap_pos h.cells h.first h.second).trans (W.to_joint _ _ _)
  have hr := scale_lower (a := a) (b := b) hn hx le_rfl le_rfl le_rfl hg P
  rw [← log_le_iff_le_exp hp]
  linarith [h.identity]

end Information.Diagram
#print axioms Information.Diagram.Conditioned
#print axioms Information.Diagram.channel_bound
