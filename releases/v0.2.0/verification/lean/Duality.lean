import LinkPrices
import Cheapest

/-! Dual price inequalities imply the existence of routing with the exact link budgets. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}

theorem convex_cap (c : Usage S R T) : Convex ℝ (Set.Iic c) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_Iic (𝕜 := ℝ) c.1 hx.1 hy.1 ha hb hab,
         convex_Iic (𝕜 := ℝ) c.2 hx.2 hy.2 ha hb hab⟩

theorem closed_cap (c : Usage S R T) : IsClosed (Set.Iic c) := by
  exact (isClosed_Iic.preimage continuous_fst).inter (isClosed_Iic.preimage continuous_snd)

variable [Fintype S] [Fintype R] [Fintype T]

theorem route [Nonempty R] {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}
    (hx : 0 ≤ x) (test : Test x a b) : Nonempty (Routing x a b) := by
  apply of_intersection
  intro disj
  obtain ⟨f,u,v,ha,hu,hb⟩ := geometric_hahn_banach_closed_compact
    (convex_cap (a,b)) (closed_cap (a,b)) (convex_usages R x) (compact_usages R x) disj
  obtain ⟨hp,hq⟩ := nonneg ha
  obtain ⟨l,hl,h⟩ := cheapest hx test _ _ hp hq
  have hv := (ha _ Set.self_mem_Iic).trans (hu.trans (hb l hl))
  rw [value, value] at hv
  exact (not_lt_of_ge h) hv

end TwoStage

#print axioms TwoStage.convex_cap
#print axioms TwoStage.closed_cap
#print axioms TwoStage.route
