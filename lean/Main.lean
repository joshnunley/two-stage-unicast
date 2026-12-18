import Duality

/-! Every zero-error two-stage code for independent messages admits fractional routing.
    Sizes are logarithms of alphabet cardinalities, in the same units throughout. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
variable [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]

theorem all_tests (C : Code X A B) : Test (size X) (size A) (size B) :=
  integral_to_real (fun _ _ => size_nonneg _ _) (fun _ _ => size_nonneg _ _)
    (fun _ _ => size_nonneg _ _) (fun h => count C h)

/-- Per-link routing in the original two stages. A single unused relay is sufficient
    if the middle layer would otherwise be empty. -/
theorem two_stage_routing [Nonempty R] (C : Code X A B) :
    Nonempty (Routing (size X) (size A) (size B)) :=
  route (fun _ _ => size_nonneg _ _) (all_tests C)

end TwoStage

#print axioms TwoStage.all_tests
#print axioms TwoStage.two_stage_routing
