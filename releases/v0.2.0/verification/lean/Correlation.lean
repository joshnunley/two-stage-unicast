import Joint

/-! Total correlation controls both ways of conditioning at a price layer. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type}
variable {I : Type} [Fintype I]

def others (f : I → Setoid Ω) (i : I) : Setoid Ω :=
  (univ.erase i).inf f

theorem other_le (f : I → Setoid Ω) {i j : I} (h : i ≠ j) : others f i ≤ f j :=
  Finset.inf_le (mem_erase.mpr ⟨Ne.symm h,mem_univ j⟩)

theorem joint_pair (f g : I → Setoid Ω) :
    joint (fun i => f i ⊓ g i) = joint f ⊓ joint g := by
  apply le_antisymm
  · exact le_inf (le_joint fun i => (joint_le _ i).trans inf_le_left)
      (le_joint fun i => (joint_le _ i).trans inf_le_right)
  · exact le_joint fun i => inf_le_inf (joint_le f i) (joint_le g i)

variable [Fintype Ω]

def TC (f : I → Setoid Ω) := (∑ i, H (f i)) - H (joint f)

theorem tc_mono {f g : I → Setoid Ω} (h : ∀ i, f i ≤ g i) : TC g ≤ TC f := by
  have hg : joint f ≤ joint g := le_joint fun i => (joint_le _ i).trans (h i)
  have hh := (upper f (joint g)).trans (sum_le_sum fun i _ => drop (f i) (joint_le g i))
  simp only [given, inf_eq_left.mpr hg, fun i => inf_eq_left.mpr (h i),
    sum_sub_distrib] at hh
  unfold TC
  linarith

variable [Nonempty Ω]

theorem tc_pos (f : I → Setoid Ω) : 0 ≤ TC f := sub_nonneg.mpr (subadd f)

theorem loss (f : I → Setoid Ω) (i : I) :
    H (f i) - TC f ≤ given (f i) (others f i) := by
  have hh := subadd_on (univ.erase i) f
  have he : f i ⊓ others f i = joint f := by
    rw [others, ← inf_insert, insert_erase (mem_univ i), joint]
  rw [given, he, TC, ← add_sum_erase _ _ (mem_univ i)]
  unfold others
  linarith

theorem conditional_cost {f z l : I → Setoid Ω}
    (hz : ∀ i, f i ≤ z i) (hl : ∀ i, f i ≤ l i) :
    (∑ i, given (z i) (l i)) ≤ given (joint z) (joint l) + TC f := by
  have hh := tc_mono (f := f) (g := fun i => z i ⊓ l i) (fun i => le_inf (hz i) (hl i))
  have hp := tc_pos l
  simp only [TC,joint_pair,given,sum_sub_distrib] at hh hp ⊢
  linarith

end Information

#print axioms Information.other_le
#print axioms Information.joint_pair
#print axioms Information.tc_mono
#print axioms Information.tc_pos
#print axioms Information.loss
#print axioms Information.conditional_cost
