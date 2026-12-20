import Entropy

/-! The entropy bound by the log alphabet size and the value at full information. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type} [Fintype Ω]

theorem sum_weights {Y : Type} [Fintype Y] (f : Ω → Y) :
    ∑ x, (mass (Setoid.ker f) x)⁻¹ ≤ (Fintype.card Y : ℝ) := by
  let a := Setoid.ker f
  calc
    _ = ∑ x, ∑ y : Y, if f x = y then (mass a x)⁻¹ else 0 := by simp [a]
    _ ≤ ∑ _ : Y, (1:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_filter]
      by_cases h : ∃ w, f w = y
      · obtain ⟨w,rfl⟩ := h
        have eq : univ.filter (fun x => f x = f w) = block a w := by
          ext x
          rw [mem_filter, in_block]
          simp [a,Setoid.ker_def,eq_comm]
        rw [eq]
        calc
          _ = ∑ _ ∈ block a w, (mass a w)⁻¹ :=
            sum_congr rfl fun _ e => congrArg Inv.inv (mass_eq (in_block.mp e)).symm
          _ ≤ 1 := by
            rw [sum_const,nsmul_eq_mul]
            exact (mul_inv_cancel₀ (positive _ _).ne').le
      · push Not at h
        simp [h]
    _ = _ := by simp

variable [Nonempty Ω]

theorem log_card {Y : Type} [Fintype Y] [Nonempty Y] (f : Ω → Y) :
    H (Setoid.ker f) ≤ log (Fintype.card Y) := by
  have hn : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := log_small _ (fun x => mul_pos (div_pos hn hm)
    (inv_pos.mpr (positive (Setoid.ker f) x))) (by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_weights f) (div_pos hn hm).le).trans
        (div_mul_cancel₀ _ hm.ne').le)
  simp only [log_mul (div_pos hn hm).ne' (inv_pos.mpr (positive _ _)).ne',
    log_div hn.ne' hm.ne', log_inv, expect_add_distrib, Fintype.expect_const] at h
  unfold H
  simp only [Fintype.expect_eq_sum_div_card, sum_neg_distrib, neg_div] at h ⊢
  linarith

omit [Nonempty Ω] in
@[simp] theorem exact_info : H (⊥ : Setoid Ω) = log (Fintype.card Ω) := by
  have h (x : Ω) : block ⊥ x = {x} := by
    ext y
    rw [in_block,mem_singleton]
    exact (eq_comm (a := x) (b := y))
  simp [H, mass,h]

end Information

#print axioms Information.sum_weights
#print axioms Information.log_card
#print axioms Information.exact_info
