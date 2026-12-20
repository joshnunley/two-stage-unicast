import Correlation

/-! Layer sums. A link of integral price p is present at levels 0 through p-1. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type}
variable {I : Type} [Fintype I]

def mask (f : I → Setoid Ω) (p : I → ℕ) (i : ℕ) : Setoid Ω :=
  joint fun r => if i < p r then f r else ⊤

theorem mask_le (f : I → Setoid Ω) (p : I → ℕ) {i : ℕ} {r : I} (h : i < p r) :
    mask f p i ≤ f r :=
  (joint_le (fun t => if i < p t then f t else ⊤) r).trans (if_pos h).le

theorem le_mask {a : Setoid Ω} {f : I → Setoid Ω} {p : I → ℕ} {i : ℕ}
    (h : ∀ r, i < p r → a ≤ f r) : a ≤ mask f p i := by
  apply le_joint
  intro r
  split
  · exact h r ‹_›
  · exact le_top

theorem pad_sum (f : ℕ → ℝ) {d n : ℕ} (h : d ≤ n) :
    (∑ i ∈ range n, if i < d then f i else 0) = ∑ i ∈ range d, f i := by
  rw [← sum_filter]
  have he : (range n).filter (fun i => i < d) = range d := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun hi => hi.trans_le h)
  rw [he]

theorem pad_le (d n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ range n, if i < d then x else 0) ≤ d * x := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left n d))
    (fun i _ _ => by split <;> simp [hx])).trans ?_
  rw [pad_sum (fun _ => x) (le_max_right n d)]
  simp

theorem mask_cost [Fintype Ω] [Nonempty Ω] {f : I → Setoid Ω} {a : I → ℝ}
    (ha : ∀ r, H (f r) ≤ a r) (p : I → ℕ) (n : ℕ) :
    (∑ i ∈ range n, H (mask f p i)) ≤ ∑ r, (p r : ℝ) * a r := by
  calc
    _ ≤ ∑ i ∈ range n, ∑ r, if i < p r then a r else 0 := by
      refine sum_le_sum fun i _ => (subadd _).trans (sum_le_sum fun r _ => ?_)
      split
      · exact ha r
      · exact trivial_info.le
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun r _ => pad_le _ _ ((nonnegative _).trans (ha r))

theorem one_le_total (p : I → ℕ) (r : I) : p r ≤ ∑ i, p i :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r)

end Information

#print axioms Information.mask_le
#print axioms Information.le_mask
#print axioms Information.pad_sum
#print axioms Information.pad_le
#print axioms Information.mask_cost
#print axioms Information.one_le_total
