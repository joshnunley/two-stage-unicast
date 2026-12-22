import Noise

/-! Conditional entropies along an order, and observations of independent rows. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type} [Fintype Ω] [Law Ω]
variable {I : Type}

/-- The observations before i in the order given by a ranking. -/
def before (s : Finset I) (ρ : I → ℕ) (f : I → Setoid Ω) (i : I) : Setoid Ω :=
  (s.filter fun j => ρ j < ρ i).inf f

/-- The chain rule along any order. -/
theorem chain_order (ρ : I → ℕ) (hρ : Function.Injective ρ) (f : I → Setoid Ω) (k : Setoid Ω)
    (s : Finset I) :
    ∑ i ∈ s, given (f i) (before s ρ f i ⊓ k) = given (s.inf f) k := by
  induction s using Finset.induction_on_max_value ρ with
  | empty => simp [given]
  | insert a s ha hm ih =>
    have hlt (x : I) (hx : x ∈ s) : ρ x < ρ a :=
      lt_of_le_of_ne (hm x hx) fun e => ha (hρ e ▸ hx)
    have h₁ : before (insert a s) ρ f a = s.inf f := by
      unfold before
      congr 1
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h,h'⟩
        · exact absurd h' (lt_irrefl _)
        · exact h
      · exact fun h => ⟨Or.inr h,hlt x h⟩
    have h₂ (i : I) (hi : i ∈ s) : before (insert a s) ρ f i = before s ρ f i := by
      unfold before
      congr 1
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h,h'⟩
        · exact absurd h' (not_lt.mpr (hm i hi))
        · exact ⟨h,h'⟩
      · exact fun h => ⟨Or.inr h.1,h.2⟩
    rw [sum_insert ha, inf_insert, chain, h₁, ← ih]
    congr 1
    exact sum_congr rfl fun i hi => by rw [h₂ i hi]

theorem independent_left {r o v : Setoid Ω} (h : H r + H o ≤ H (r ⊓ o)) (hv : o ≤ v) :
    H r + H v ≤ H (r ⊓ v) := by
  have := drop r hv
  unfold given at this
  linarith

/-- Side information from an independent source does not change a conditional entropy. -/
theorem independent_side {r o a u v : Setoid Ω} (h : H r + H o ≤ H (r ⊓ o)) (ha : r ≤ a)
    (hu : r ≤ u) (hv : o ≤ v) : given a u ≤ given a (u ⊓ v) := by
  have h₁ := independent_left h hv
  rw [add_comm, inf_comm] at h₁
  have h₂ := independent_left h₁ (le_inf ha hu)
  have h₃ : H (u ⊓ v) ≤ H u + H v := by
    have := at_most u v
    unfold given at this
    linarith
  unfold given
  rw [← inf_assoc, inf_comm (a ⊓ u) v]
  linarith

variable [Fintype I]

/-- Rows with additive entropy. Each row is then independent of all the others. -/
theorem split_rows {f : I → Setoid Ω} (h : ∑ i, H (f i) ≤ H (joint f)) (i : I) :
    H (f i) + H (others f i) ≤ H (f i ⊓ others f i) := by
  have h₁ : H (others f i) ≤ ∑ j ∈ univ.erase i, H (f j) := by
    unfold others
    exact subadd_on _ f
  have h₂ : joint f = f i ⊓ others f i := by
    refine le_antisymm (le_inf (joint_le f i) (Finset.le_inf fun j _ => joint_le f j)) ?_
    refine le_joint fun j => ?_
    by_cases hj : i = j
    · exact hj ▸ inf_le_left
    · exact inf_le_right.trans (other_le f hj)
  rw [← h₂]
  rw [← add_sum_erase univ (fun j => H (f j)) (mem_univ i)] at h
  linarith

end Information

#print axioms Information.chain_order
#print axioms Information.independent_left
#print axioms Information.independent_side
#print axioms Information.split_rows
