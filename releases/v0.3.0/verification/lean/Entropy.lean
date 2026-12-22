import Fibers
import Mathlib.Algebra.BigOperators.Field

/-! Entropy of finite observations under an arbitrary law, in nats.
    Refinement of partitions reverses the order on information. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type} [Fintype Ω] [Law Ω]
open Law

/-- The mean of minus the log probability of the observed class. -/
def H (a : Setoid Ω) := -∑ x, prob x * log (mass a x)
def given (a b : Setoid Ω) := H (a ⊓ b) - H b

theorem mean_mono {f g : Ω → ℝ} (h : ∀ x, 0 < prob x → f x ≤ g x) :
    ∑ x, prob x * f x ≤ ∑ x, prob x * g x := by
  refine sum_le_sum fun x _ => ?_
  rcases (nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem mono {a b : Setoid Ω} (h : a ≤ b) : H b ≤ H a :=
  neg_le_neg (mean_mono fun x hx => log_le_log (positive a hx) (mass_mono h x))

theorem log_small (f : Ω → ℝ) (hp : ∀ x, 0 < prob x → 0 < f x) (h : ∑ x, prob x * f x ≤ 1) :
    ∑ x, prob x * log (f x) ≤ 0 := by
  refine (mean_mono fun x hx => log_le_sub_one_of_pos (hp x hx)).trans ?_
  simp only [mul_sub, mul_one, sum_sub_distrib, total]
  exact sub_nonpos.mpr h

theorem budget {a b c : Setoid Ω} (ha : a ≤ c) (hb : b ≤ c) :
    ∑ x, prob x * (mass b x * (mass a x / mass (a ⊓ b) x / mass c x)) ≤ 1 := by
  rw [rev_sum, ← total (Ω := Ω)]
  refine sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left ?_ (nonneg y)).trans (mul_one _).le
  have eq (x : Ω) (hx : x ∈ block b y) : mass c x = mass c y :=
    (mass_eq (Setoid.le_def.mp hb (in_block.mp hx))).symm
  calc
    _ = (∑ x ∈ block b y, prob x * (mass a x / mass (a ⊓ b) x)) / mass c y := by
      rw [sum_div]
      exact sum_congr rfl fun x hx => by rw [eq x hx, mul_div_assoc]
    _ ≤ 1 := div_le_one_of_le₀ (normalize ha hb y) (mass_nonneg c y)

theorem mean_add (f g : Ω → ℝ) :
    ∑ x, prob x * (f x + g x) = ∑ x, prob x * f x + ∑ x, prob x * g x := by
  simp only [mul_add, sum_add_distrib]

theorem mean_sub (f g : Ω → ℝ) :
    ∑ x, prob x * (f x - g x) = ∑ x, prob x * f x - ∑ x, prob x * g x := by
  simp only [mul_sub, sum_sub_distrib]

theorem submod {a b c : Setoid Ω} (ha : a ≤ c) (hb : b ≤ c) :
    H (a ⊓ b) + H c ≤ H a + H b := by
  have he := log_small _ (fun x hx => mul_pos (positive b hx)
    (div_pos (div_pos (positive a hx) (positive (a ⊓ b) hx)) (positive c hx))) (budget ha hb)
  have hs : ∑ x, prob x * log (mass b x * (mass a x / mass (a ⊓ b) x / mass c x)) =
      ∑ x, prob x * (log (mass b x) + (log (mass a x) - log (mass (a ⊓ b) x) - log (mass c x))) := by
    refine sum_congr rfl fun x _ => ?_
    rcases (nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    · have h (k : Setoid Ω) := positive k hx
      rw [log_mul (h _).ne' (div_pos (div_pos (h _) (h _)) (h _)).ne',
        log_div (div_pos (h _) (h _)).ne' (h _).ne', log_div (h _).ne' (h _).ne']
  rw [hs, mean_add, mean_sub, mean_sub] at he
  unfold H
  linarith

theorem drop {b c : Setoid Ω} (a : Setoid Ω) (h : b ≤ c) : given a b ≤ given a c := by
  have hh := submod (inf_le_right (a := a) (b := c)) h
  rw [inf_assoc, inf_eq_right.mpr h] at hh
  unfold given
  linarith

theorem positive_given (a b : Setoid Ω) : 0 ≤ given a b :=
  sub_nonneg.mpr (mono inf_le_right)

@[simp] theorem trivial_info : H (⊤ : Setoid Ω) = 0 := by
  have he : ∀ x : Ω, block ⊤ x = univ := by
    intro x; ext y; rw [in_block]; exact iff_of_true trivial (mem_univ _)
  simp [H,mass,he,total]

theorem nonnegative (a : Setoid Ω) : 0 ≤ H a :=
  (trivial_info (Ω := Ω)).symm.le.trans (mono le_top)

theorem at_most (a b : Setoid Ω) : given a b ≤ H a := by
  simpa [given] using drop a (le_top (a := b))

end Information

#print axioms Information.H
#print axioms Information.mono
#print axioms Information.log_small
#print axioms Information.budget
#print axioms Information.submod
#print axioms Information.drop
#print axioms Information.positive_given
#print axioms Information.trivial_info
#print axioms Information.nonnegative
#print axioms Information.at_most
