import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choosing codewords one at a time. Every label, and not just the average
    label, is decoded with probability at least one quarter. -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Channel
variable {A B : Type} [Fintype A] [Fintype B]

/-- p is an input law and V a kernel. G marks typical pairs. An output has
    probability at most β times its conditional probability on typical pairs. -/
theorem greedy (p : A → ℝ) (V : A → B → ℝ) (G : A → B → Prop) {β : ℝ}
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) (hV : ∀ a b, 0 ≤ V a b)
    (hV' : ∀ a, ∑ b, V a b ≤ 1) (hβ : 0 ≤ β)
    (hG : 3 / 4 ≤ ∑ a, p a * ∑ b with G a b, V a b)
    (hd : ∀ a b, G a b → ∑ x, p x * V x b ≤ β * V a b) (k : ℕ) (hk : k * β ≤ 1 / 2) :
    ∃ (c : ℕ → A) (dec : B → ℕ),
      (∀ i < k, 1 / 4 ≤ ∑ b with dec b = i ∧ G (c i) b, V (c i) b) ∧
      ∑ b with dec b < k, ∑ x, p x * V x b ≤ k * β := by
  induction k with
  | zero =>
    have : Nonempty A := by
      by_contra! h
      simp at ht
    exact ⟨fun _ => Classical.arbitrary A, fun _ => 0, by simp, by simp⟩
  | succ k ih =>
    have hk' : (k : ℝ) * β ≤ 1 / 2 := by
      push_cast at hk
      linarith
    obtain ⟨c,dec,hc,hu⟩ := ih hk'
    have hq (b : B) : 0 ≤ ∑ x, p x * V x b := sum_nonneg fun x _ => mul_nonneg (hp x) (hV x b)
    -- the typical outputs that are still free
    have hfree : 1 / 4 ≤ ∑ a, p a * ∑ b with ¬ dec b < k ∧ G a b, V a b := by
      have hsplit (a : A) : ∑ b with G a b, V a b ≤
          (∑ b with ¬ dec b < k ∧ G a b, V a b) + ∑ b with dec b < k, V a b := by
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun b _ => ?_
        by_cases h₁ : G a b <;> by_cases h₂ : dec b < k <;> simp [h₁, h₂, hV a b]
      have hused : ∑ a, p a * ∑ b with dec b < k, V a b ≤ 1 / 2 := by
        refine le_trans (le_of_eq ?_) (hu.trans hk')
        simp_rw [mul_sum]
        exact sum_comm
      have := sum_le_sum fun a (_ : a ∈ univ) => mul_le_mul_of_nonneg_left (hsplit a) (hp a)
      simp only [mul_add, sum_add_distrib] at this
      linarith
    obtain ⟨a,ha⟩ : ∃ a, 1 / 4 ≤ ∑ b with ¬ dec b < k ∧ G a b, V a b := by
      by_contra hn
      have h (a : A) := not_le.mp (not_exists.mp hn a)
      have hle := sum_le_sum fun a (_ : a ∈ univ) => mul_le_mul_of_nonneg_left (h a).le (hp a)
      rw [← sum_mul, ht, one_mul] at hle
      have heq := le_antisymm hle hfree
      have hz := (sum_eq_sum_iff_of_le fun a (_ : a ∈ univ) =>
        mul_le_mul_of_nonneg_left (h a).le (hp a)).mp (by rw [heq, ← sum_mul, ht, one_mul])
      have h0 : ∀ a, p a = 0 := fun a => by
        by_contra hne
        exact (h a).ne (mul_left_cancel₀ hne (hz a (mem_univ a)))
      simp [h0] at ht
    refine ⟨Function.update c k a,
      fun b => if dec b < k then dec b else if G a b then k else k + 1, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Function.update_of_ne hi.ne]
        refine (hc i hi).trans (le_of_eq (sum_congr (filter_congr fun b _ => ?_) fun _ _ => rfl))
        by_cases h : dec b < k
        · simp [h]
        · by_cases h' : G a b
          · simp only [h, h', if_false, if_true]
            constructor <;> rintro ⟨h₁,_⟩ <;> omega
          · simp only [h, h', if_false]
            constructor <;> rintro ⟨h₁,_⟩ <;> omega
      · rw [Function.update_self]
        refine ha.trans (le_of_eq (sum_congr (filter_congr fun b _ => ?_) fun _ _ => rfl))
        by_cases h : dec b < i
        · simp only [h, if_true, not_true, false_and, false_iff, not_and]
          intro h'; omega
        · by_cases h' : G a b <;> simp [h, h']
    · have hset : ∑ b with (if dec b < k then dec b else if G a b then k else k + 1) < k + 1,
          ∑ x, p x * V x b ≤ (∑ b with dec b < k, ∑ x, p x * V x b) +
            ∑ b with G a b, ∑ x, p x * V x b := by
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun b _ => ?_
        by_cases h : dec b < k
        · by_cases h' : G a b <;> simp [h, h', hq b, Nat.lt_succ_of_lt h]
        · by_cases h' : G a b <;> simp [h, h']
      have hone : ∑ b with G a b, ∑ x, p x * V x b ≤ β := by
        calc
          _ ≤ ∑ b with G a b, β * V a b := sum_le_sum fun b hb => hd a b (mem_filter.mp hb).2
          _ ≤ β * ∑ b, V a b := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun b _ _ => hV a b) hβ
          _ ≤ β := (mul_le_mul_of_nonneg_left (hV' a) hβ).trans (mul_one β).le
      push_cast
      linarith

end Channel

#print axioms Channel.greedy
