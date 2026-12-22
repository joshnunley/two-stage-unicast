import Routes
import Scaling

/-! Put each commodity through a cheapest relay for the given prices. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]

def via (x : S → T → ℝ) (k : S → T → R) : Weights S R T :=
  fun s t r => if r = k s t then x s t else 0

omit [Fintype S] [Fintype T] in
theorem via_mem {x : S → T → ℝ} (hx : 0 ≤ x) (k : S → T → R) :
    via x k ∈ assignments R x := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s t r
    change (0:ℝ) ≤ _
    unfold via
    split
    · exact hx s t
    · exact le_rfl
  · intro s t r
    unfold via
    split
    · exact le_rfl
    · exact hx s t
  · simp [via]

theorem first_cost (p : S → R → ℝ) (x : S → T → ℝ) (k : S → T → R) :
    cost p (loads S R T (via x k)).1 = cost (fun s t => p s (k s t)) x := by
  change (∑ s, ∑ r, p s r * ∑ t, via x k s t r) = _
  apply sum_congr rfl
  intro s _
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [via]

theorem second_cost (q : R → T → ℝ) (x : S → T → ℝ) (k : S → T → R) :
    cost q (loads S R T (via x k)).2 = cost (fun s t => q (k s t) t) x := by
  change (∑ r, ∑ t, q r t * ∑ s, via x k s t r) = _
  unfold cost
  rw [sum_comm, sum_comm (f := fun s t => q (k s t) t * x s t)]
  apply sum_congr rfl
  intro t _
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [via]

theorem cheapest [Nonempty R] {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}
    (hx : 0 ≤ x) (test : Test x a b) (p : S → R → ℝ) (q : R → T → ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ l ∈ usages R x, cost p l.1 + cost q l.2 ≤ cost p a + cost q b := by
  have h : ∀ s t, ∃ i, ∀ r, p s i + q i t ≤ p s r + q r t := by
    intro s t
    obtain ⟨i,_,hi⟩ := exists_min_image univ (fun r => p s r + q r t) univ_nonempty
    exact ⟨i,fun r => hi r (mem_univ _)⟩
  choose k hk using h
  refine ⟨_,⟨via x k,via_mem hx k,rfl⟩,?_⟩
  rw [first_cost, second_cost]
  have h₀ := test (fun s t => p s (k s t) + q (k s t) t) p q
    (fun s t => add_nonneg (hp _ _) (hq _ _)) hp hq (fun s r t => hk s t r)
  simpa only [cost, add_mul, sum_add_distrib] using h₀

end TwoStage

#print axioms TwoStage.via_mem
#print axioms TwoStage.first_cost
#print axioms TwoStage.second_cost
#print axioms TwoStage.cheapest
