import Counting
import Averages
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Observations on a finite sample space with an arbitrary probability law.
    An observation is represented by its partition of the sample space. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real

/-- A probability law on a finite sample space. Atoms of mass zero are allowed. -/
class Law (Ω : Type) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  total : ∑ x, prob x = 1

namespace Information
variable {Ω : Type} [Fintype Ω]
open Law

/-- The uniform law on a nonempty finite set. -/
@[reducible] def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  prob _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp

def block (a : Setoid Ω) (x : Ω) : Finset Ω := univ.filter (a.r x)

@[simp] theorem in_block {a : Setoid Ω} {x y : Ω} : y ∈ block a x ↔ a x y := by
  simp [block]

theorem same {a : Setoid Ω} {x y : Ω} (h : a x y) : block a x = block a y := by
  ext z
  simp only [in_block]
  exact ⟨fun e => a.iseqv.trans (a.iseqv.symm h) e,fun e => a.iseqv.trans h e⟩

variable [Law Ω]

/-- The probability of the class of x. -/
def mass (a : Setoid Ω) (x : Ω) : ℝ := ∑ y ∈ block a x, prob y

theorem mass_nonneg (a : Setoid Ω) (x : Ω) : 0 ≤ mass a x := sum_nonneg fun y _ => nonneg y

theorem atom_le (a : Setoid Ω) (x : Ω) : prob x ≤ mass a x :=
  single_le_sum (f := prob) (fun y _ => nonneg y) (in_block.mpr (a.iseqv.refl x))

theorem positive (a : Setoid Ω) {x : Ω} (h : 0 < prob x) : 0 < mass a x :=
  h.trans_le (atom_le a x)

theorem mass_eq {a : Setoid Ω} {x y : Ω} (h : a x y) : mass a x = mass a y := by
  unfold mass
  rw [same h]

theorem mass_mono {a b : Setoid Ω} (h : a ≤ b) (x : Ω) : mass a x ≤ mass b x :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hy => in_block.mpr (Setoid.le_def.mp h (in_block.mp hy))) (fun y _ _ => nonneg y)

theorem rev_sum (b : Setoid Ω) (f : Ω → ℝ) :
    ∑ x, prob x * (mass b x * f x) = ∑ y, prob y * ∑ x ∈ block b y, prob x * f x := by
  simp_rw [mass, block, sum_filter, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : b x y
  · rw [if_pos h, if_pos (b.iseqv.symm h)]; ring
  · rw [if_neg h, if_neg fun e => h (b.iseqv.symm e)]; ring

theorem one_block (a b : Setoid Ω) (y z : Ω) :
    ∑ x ∈ block b y, (if a x z then prob x * (mass (a ⊓ b) x)⁻¹ else 0) ≤ (1:ℝ) := by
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
      _ = ∑ x ∈ block (a ⊓ b) w, prob x * (mass (a ⊓ b) w)⁻¹ := by
        exact sum_congr rfl fun _ h => by rw [mass_eq (in_block.mp h)]
      _ = mass (a ⊓ b) w * (mass (a ⊓ b) w)⁻¹ := by rw [← sum_mul]; rfl
      _ ≤ 1 := mul_inv_le_one
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact zero_le_one

theorem normalize {a b c : Setoid Ω} (ha : a ≤ c) (hb : b ≤ c) (y : Ω) :
    ∑ x ∈ block b y, prob x * (mass a x / mass (a ⊓ b) x) ≤ mass c y := by
  have h (x : Ω) (hx : x ∈ block b y) :
      prob x * (mass a x / mass (a ⊓ b) x) =
        ∑ z ∈ block c y, prob z * (if a x z then prob x * (mass (a ⊓ b) x)⁻¹ else 0) := by
    have he : (block c y).filter (a.r x) = block a x := by
      ext z
      simp only [mem_filter,in_block]
      exact and_iff_right_of_imp fun hz =>
        c.iseqv.trans (Setoid.le_def.mp hb (in_block.mp hx)) (Setoid.le_def.mp ha hz)
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, he, ← sum_mul, div_eq_mul_inv]
    change _ = mass a x * _
    ring
  rw [sum_congr rfl h, sum_comm]
  simp_rw [← mul_sum]
  exact sum_le_sum fun z _ =>
    (mul_le_mul_of_nonneg_left (one_block a b y z) (nonneg z)).trans (mul_one _).le

end Information

#print axioms Information.uniform
#print axioms Information.in_block
#print axioms Information.mass_nonneg
#print axioms Information.positive
#print axioms Information.same
#print axioms Information.mass_eq
#print axioms Information.mass_mono
#print axioms Information.rev_sum
#print axioms Information.one_block
#print axioms Information.normalize
