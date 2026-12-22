import Padding
import Counting

/-! A finite inequality for the fraction of independent uniform inputs decoded exactly.
    Its exponent is useful when the network is fixed and the block size grows. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
variable {m : ℕ} {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}
variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
variable [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]

open Real

def success (C : Attempt X A B) :=
  (Fintype.card {x // works C x} : ℝ) / Fintype.card (Inputs X)

theorem log_tables (X : S → T → Type) [∀ s t, Fintype (X s t)] [∀ s t, Nonempty (X s t)]
    (hd : ∀ s t, d s t < m) :
    log (Fintype.card (Tables X m)) =
    natCost d (size X) + natCost (rest d m) (size X) := by
  unfold Tables Rectangles.Lists natCost cost
  rw [log_family, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, log_family, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [← add_mul, ← Nat.cast_add]
  unfold rest
  rw [Nat.add_sub_of_le (hd s t).le]
  rfl

omit [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)] in
theorem bound (C : Attempt X A B) (hm : 1 ≤ m) (hd : ∀ s t, d s t < m) (h : Prices d p q) :
    success C ^ (m ^ Fintype.card S) ≤
      ((Fintype.card (Copies X (rest d m)) : ℝ) *
      (Fintype.card (Copies A p) * (Fintype.card (Copies B q) : ℝ))) /
      Fintype.card (Tables X m) := by
  have hc := Fintype.card_le_of_injective _ (store_injective C hm hd h)
  rw [Fintype.card_prod, Fintype.card_prod] at hc
  refine (Rectangles.density (works C) hm).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hc

theorem log_bound (C : Attempt X A B) (hm : 1 ≤ m) (hd : ∀ s t, d s t < m)
    (h : Prices d p q) (hs : 0 < success C) :
    (m:ℝ) ^ Fintype.card S * log (success C) ≤
      natCost p (size A) + natCost q (size B) - natCost d (size X) := by
  have hh : ∀ (F : Type) [Fintype F] [Nonempty F], (Fintype.card F : ℝ) ≠ 0 :=
    fun _ _ _ => by exact_mod_cast Fintype.card_ne_zero
  have he := Real.log_le_log (pow_pos hs _) (bound C hm hd h)
  rw [Real.log_pow, Nat.cast_pow, Real.log_div
    (mul_ne_zero (hh _) (mul_ne_zero (hh _) (hh _))) (hh _),
    Real.log_mul (hh _) (mul_ne_zero (hh _) (hh _)), Real.log_mul (hh _) (hh _),
    log_copies, log_copies, log_copies, log_tables X hd] at he
  linarith

theorem success_bound (C : Attempt X A B) (hm : 1 ≤ m) (hd : ∀ s t, d s t < m)
    (h : Prices d p q) :
    success C ≤ exp ((natCost p (size A) + natCost q (size B) - natCost d (size X)) /
      (m:ℝ) ^ Fintype.card S) := by
  by_cases hs : 0 < success C
  · rw [← Real.log_le_iff_le_exp hs, le_div_iff₀ (by positivity), mul_comm]
    exact log_bound C hm hd h hs
  · exact (le_of_not_gt hs).trans (exp_pos _).le

end TwoStage

#print axioms TwoStage.log_tables
#print axioms TwoStage.bound
#print axioms TwoStage.log_bound
#print axioms TwoStage.success_bound
