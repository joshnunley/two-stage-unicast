import Counting
import Averages
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform finite observations, represented by their partitions. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type} [Fintype Ω]

def block (a : Setoid Ω) (x : Ω) : Finset Ω := univ.filter (a.r x)
def mass (a : Setoid Ω) (x : Ω) : ℝ := (block a x).card

@[simp] theorem in_block {a : Setoid Ω} {x y : Ω} : y ∈ block a x ↔ a x y := by
  simp [block]

theorem positive (a : Setoid Ω) (x : Ω) : 0 < mass a x := by
  have : 0 < (block a x).card := card_pos.mpr ⟨x,in_block.mpr (a.iseqv.refl _)⟩
  unfold mass
  exact_mod_cast this

theorem same {a : Setoid Ω} {x y : Ω} (h : a x y) : block a x = block a y := by
  ext z
  simp only [in_block]
  exact ⟨fun e => a.iseqv.trans (a.iseqv.symm h) e,fun e => a.iseqv.trans h e⟩

theorem mass_eq {a : Setoid Ω} {x y : Ω} (h : a x y) : mass a x = mass a y := by
  unfold mass
  rw [same h]

theorem rev_sum (b : Setoid Ω) (f : Ω → ℝ) :
    ∑ x, mass b x * f x = ∑ y, ∑ x ∈ block b y, f x := by
  simp_rw [block, sum_filter]
  rw [sum_comm (f := fun y x => if b y x then f x else 0)]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ y, b y x ↔ b x y := fun _ => ⟨b.iseqv.symm,b.iseqv.symm⟩
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem one_block (a b : Setoid Ω) (y z : Ω) :
    ∑ x ∈ block b y, (if a x z then (mass (a ⊓ b) x)⁻¹ else 0) ≤ (1:ℝ) := by
  rw [← sum_filter]
  by_cases h : ((block b y).filter fun x => a x z).Nonempty
  · obtain ⟨w,hw⟩ := h
    obtain ⟨hb,ha⟩ := mem_filter.mp hw
    have he : ((block b y).filter fun x => a x z) = block (a ⊓ b) w := by
      rw [same (in_block.mp hb)]
      ext x
      simp only [mem_filter,in_block]
      exact ⟨fun e => ⟨a.iseqv.trans ha (a.iseqv.symm e.2),e.1⟩,
        fun e => ⟨e.2,a.iseqv.trans (a.iseqv.symm e.1) ha⟩⟩
    rw [he]
    calc
      _ = ∑ _ ∈ block (a ⊓ b) w, (mass (a ⊓ b) w)⁻¹ := by
        exact sum_congr rfl fun _ h => congrArg Inv.inv (mass_eq (in_block.mp h)).symm
      _ ≤ 1 := by
        apply le_of_eq
        rw [sum_const,nsmul_eq_mul]
        exact mul_inv_cancel₀ (positive _ _).ne'
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact zero_le_one

theorem normalize {a b c : Setoid Ω} (ha : a ≤ c) (hb : b ≤ c) (y : Ω) :
    ∑ x ∈ block b y, mass a x / mass (a ⊓ b) x ≤ mass c y := by
  let w := fun x z => if a x z then (mass (a ⊓ b) x)⁻¹ else 0
  have h (x : Ω) (hx : x ∈ block b y) :
      mass a x / mass (a ⊓ b) x = ∑ z ∈ block c y, w x z := by
    have he : (block c y).filter (a.r x) = block a x := by
      ext z
      simp only [mem_filter,in_block]
      exact and_iff_right_of_imp fun hz =>
        c.iseqv.trans (Setoid.le_def.mp hb (in_block.mp hx)) (Setoid.le_def.mp ha hz)
    unfold w
    rw [← sum_filter, he, sum_const,nsmul_eq_mul,div_eq_mul_inv]
    rfl
  rw [sum_congr rfl h, sum_comm]
  exact (sum_le_sum (s := block c y) (fun z _ => one_block a b y z)).trans
    (by simp [mass])

end Information

#print axioms Information.in_block
#print axioms Information.positive
#print axioms Information.same
#print axioms Information.mass_eq
#print axioms Information.rev_sum
#print axioms Information.one_block
#print axioms Information.normalize
