import Counting
import Mathlib.Tactic.Linarith

/-! Scaling and rounding reduce real price inequalities to integral ones. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]

def Test (x : S → T → ℝ) (a : S → R → ℝ) (b : R → T → ℝ) : Prop :=
  ∀ (d : S → T → ℝ) (p : S → R → ℝ) (q : R → T → ℝ),
    0 ≤ d → 0 ≤ p → 0 ≤ q → (∀ s r t, d s t ≤ p s r + q r t) →
      cost d x ≤ cost p a + cost q b

def rounded (n : ℕ) (p : S → T → ℝ) (s : S) (t : T) := ⌈(n:ℝ) * p s t⌉₊

omit [Fintype S] [Fintype R] [Fintype T] in
theorem rounded_prices (n : ℕ) {d : S → T → ℝ} {p : S → R → ℝ} {q : R → T → ℝ}
    (h : ∀ s r t, d s t ≤ p s r + q r t) :
    Prices (rounded n d) (rounded n p) (rounded n q) := by
  intro s r t
  unfold rounded
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add]
  apply le_trans (mul_le_mul_of_nonneg_left (h s r t) (Nat.cast_nonneg n))
  rw [mul_add]
  exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)

theorem down (n : ℕ) (p : S → T → ℝ) {x : S → T → ℝ} (hx : 0 ≤ x) :
    n * cost p x ≤ natCost (rounded n p) x := by
  unfold natCost cost
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hx s t)

theorem up (n : ℕ) {p x : S → T → ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    natCost (rounded n p) x ≤ n * cost p x + cost 1 x := by
  unfold natCost cost
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) (hp s t))).le (hx s t)

theorem integral_to_real
    {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ {d p q}, Prices d p q → natCost d x ≤ natCost p a + natCost q b) :
    Test x a b := by
  intro d p q hd hp hq hpath
  by_contra! bad
  let gap := cost d x - (cost p a + cost q b)
  have hg : 0 < gap := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := exists_nat_gt ((cost 1 a + cost 1 b) / gap)
  have ho := (div_lt_iff₀ hg).mp hn
  have ht := h (rounded_prices n hpath)
  have hl := down n d hx
  have hu := up n hp ha
  have hv := up n hq hb
  unfold gap at ho
  linarith

end TwoStage

#print axioms TwoStage.rounded_prices
#print axioms TwoStage.down
#print axioms TwoStage.up
#print axioms TwoStage.integral_to_real
