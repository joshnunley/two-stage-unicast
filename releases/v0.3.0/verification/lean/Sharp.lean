import SuccessSet

/-! A finite, unit-constant extremely strong converse for noiseless links. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]
open Information Real
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
variable [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]

omit [∀ s t, Nonempty (X s t)] [∀ r t, Fintype (B r t)] [∀ r t, Nonempty (B r t)] in
theorem first_budget (C : Attempt X A B) [Law (World C)] :
    (observation C).First 0 (size A) := by
  refine ⟨fun s r => (determined (encode C s r)).le, ?_, size_nonneg⟩
  intro s r
  simp only [Pi.zero_apply, add_zero]
  exact log_card (fun w : World C => C.send s r (w.val s))

omit [∀ s t, Nonempty (X s t)] [∀ s r, Fintype (A s r)] [∀ s r, Nonempty (A s r)] in
theorem second_budget (C : Attempt X A B) [Law (World C)] :
    (observation C).Second 0 (size B) := by
  refine ⟨fun r t => (determined (forward C r t)).le, ?_, size_nonneg⟩
  intro r t
  simp only [Pi.zero_apply, add_zero]
  exact log_card (fun w : World C => C.relay r t (fun s => C.send s r (w.val s)))

/-- One routing simultaneously loses at most log(1/success) at every endpoint. -/
theorem sharp (C : Attempt X A B) (h : 0 < success C) :
    Nonempty (PartialRouting (size X) (size A) (size B) (-log (success C))) := by
  let := populated C h
  let : Law (World C) := uniform _
  rw [← gap_success C h]
  apply Diagram.partial_routing
  · exact fun s t => log_card (fun w : World C => w.val s t)
  · exact first_budget C
  · exact second_budget C

/-- A lower bound on the least feasible loss budget gives an upper bound on
    joint success. This includes zero success without taking its logarithm. -/
theorem sharp_bound (C : Attempt X A B) {δ : ℝ}
    (lower : ∀ g : ℝ, Nonempty (PartialRouting (size X) (size A) (size B) g) → δ ≤ g) :
    success C ≤ exp (-δ) := by
  by_cases h : 0 < success C
  · rw [← log_le_iff_le_exp h]
    linarith [lower _ (sharp C h)]
  · exact (le_of_not_gt h).trans (exp_pos _).le

/-- The integral price bound, with arbitrary prices u and v for the extra relay. -/
theorem covered_prices (C : Attempt X A B) (hs : 0 < success C)
    {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}
    {u : S → ℕ} {v : T → ℕ} (h : Prices d p q) (hc : ∀ s t, d s t ≤ u s + v t) :
    natCost d (size X) ≤ natCost p (size A) + natCost q (size B) +
      ((∑ s, (u s : ℝ)) + ∑ t, (v t : ℝ)) * (-log (success C)) := by
  let := populated C hs
  let : Law (World C) := uniform _
  rw [← gap_success C hs]
  exact (observation C).inequality
    (fun s t => log_card (fun w : World C => w.val s t))
    (first_budget C) (second_budget C) h hc

end TwoStage

#print axioms TwoStage.first_budget
#print axioms TwoStage.second_budget
#print axioms TwoStage.sharp
#print axioms TwoStage.sharp_bound
#print axioms TwoStage.covered_prices
