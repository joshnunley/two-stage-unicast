import Fibers

/-! Entropy of finite observations. Refinement reverses the order on information. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type} [Fintype Ω]

def H (a : Setoid Ω) := log (Fintype.card Ω) - 𝔼 x, log (mass a x)
def given (a b : Setoid Ω) := H (a ⊓ b) - H b

theorem mono {a b : Setoid Ω} (h : a ≤ b) : H b ≤ H a := by
  refine sub_le_sub_left (expect_le_expect fun x _ => log_le_log (positive a x) ?_) _
  unfold mass
  apply Nat.cast_le.mpr
  exact card_le_card fun _ hy => in_block.mpr (Setoid.le_def.mp h (in_block.mp hy))

theorem log_small (f : Ω → ℝ) (hp : ∀ x, 0 < f x) (h : ∑ x, f x ≤ Fintype.card Ω) :
    𝔼 x, log (f x) ≤ 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  refine (sum_le_sum fun x _ => log_le_sub_one_of_pos (hp x)).trans ?_
  simpa [sum_sub_distrib] using sub_nonpos.mpr h

theorem budget {a b c : Setoid Ω} (ha : a ≤ c) (hb : b ≤ c) :
    ∑ x, mass b x * (mass a x / mass (a ⊓ b) x / mass c x) ≤ Fintype.card Ω := by
  rw [rev_sum]
  calc
    _ ≤ ∑ _ : Ω, (1:ℝ) := by
      refine sum_le_sum fun y _ => ?_
      have eq (x : Ω) (hx : x ∈ block b y) : mass c x = mass c y :=
        (mass_eq (Setoid.le_def.mp hb (in_block.mp hx))).symm
      calc
        _ = ∑ x ∈ block b y, mass a x / mass (a ⊓ b) x / mass c y := by
          exact sum_congr rfl fun x hx => by rw [eq x hx]
        _ ≤ 1 := by
          simp_rw [div_eq_mul_inv]
          rw [← sum_mul, ← div_eq_mul_inv]
          simp_rw [← div_eq_mul_inv]
          exact (div_le_one (positive _ _)).mpr (normalize ha hb y)
    _ = _ := by simp

theorem submod {a b c : Setoid Ω} (ha : a ≤ c) (hb : b ≤ c) :
    H (a ⊓ b) + H c ≤ H a + H b := by
  have he := log_small _ (fun x => mul_pos (positive b x)
    (div_pos (div_pos (positive a x) (positive (a ⊓ b) x)) (positive c x))) (budget ha hb)
  simp only [log_mul (positive _ _).ne' (div_pos (div_pos (positive _ _) (positive _ _))
      (positive _ _)).ne',log_div (div_pos (positive _ _) (positive _ _)).ne' (positive _ _).ne',
      log_div (positive _ _).ne' (positive _ _).ne', expect_add_distrib, expect_sub_distrib] at he
  unfold H
  linarith

theorem drop {b c : Setoid Ω} (a : Setoid Ω) (h : b ≤ c) : given a b ≤ given a c := by
  have hh := submod (inf_le_right (a := a) (b := c)) h
  rw [inf_assoc, inf_eq_right.mpr h] at hh
  unfold given
  linarith

theorem positive_given (a b : Setoid Ω) : 0 ≤ given a b :=
  sub_nonneg.mpr (mono inf_le_right)

theorem full (a : Setoid Ω) : H a ≤ log (Fintype.card Ω) := by
  apply sub_le_self
  exact expect_nonneg fun x _ => log_nonneg (by
    unfold mass
    have : 1 ≤ (block a x).card := card_pos.mpr ⟨x,in_block.mpr (a.iseqv.refl _)⟩
    exact_mod_cast this)

variable [Nonempty Ω]

@[simp] theorem trivial_info : H (⊤ : Setoid Ω) = 0 := by
  have he : ∀ x : Ω, block ⊤ x = univ := by
    intro x; ext y; rw [in_block]; exact iff_of_true trivial (mem_univ _)
  simp [H,mass,he]

theorem nonnegative (a : Setoid Ω) : 0 ≤ H a :=
  (trivial_info (Ω := Ω)).symm.le.trans (mono le_top)

theorem at_most (a b : Setoid Ω) : given a b ≤ H a := by
  simpa [given] using drop a (le_top (a := b))

end Information

#print axioms Information.mono
#print axioms Information.log_small
#print axioms Information.budget
#print axioms Information.submod
#print axioms Information.drop
#print axioms Information.positive_given
#print axioms Information.full
#print axioms Information.trivial_info
#print axioms Information.nonnegative
#print axioms Information.at_most
