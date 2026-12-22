import Main
import Probability

/-! A fixed rate vector outside the routing region forces exponentially small probability
    of simultaneous success. The exponent is uniform over all finite alphabets and codes. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]

theorem mono (d : S → T → ℕ) {x y : S → T → ℝ} (h : x ≤ y) :
    natCost d x ≤ natCost d y :=
  sum_le_sum fun s _ => sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (h s t) (Nat.cast_nonneg _)

theorem scale (d : S → T → ℕ) (n : ℝ) (x : S → T → ℝ) :
    natCost d (n • x) = n * natCost d x := by
  simp only [natCost, cost, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm n]

theorem witness [Nonempty R] {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (no : ¬ Nonempty (Routing x a b)) :
    ∃ d p q, Prices d p q ∧ natCost p a + natCost q b < natCost d x := by
  by_contra h
  apply no
  apply route hx
  apply integral_to_real hx ha hb
  intro d p q hp
  exact le_of_not_gt fun hlt => h ⟨d,p,q,hp,hlt⟩

theorem strong_converse [Nonempty R] {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (no : ¬ Nonempty (Routing x a b)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℝ,
      ∀ {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
        [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
        [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
        (C : Attempt X A B),
      n • x ≤ size X → size A ≤ n • a → size B ≤ n • b →
        success C ≤ Real.exp (-c * n) := by
  obtain ⟨d,p,q,h,hgap⟩ := witness hx ha hb no
  let m := (∑ s, ∑ t, d s t) + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hd : ∀ s t, d s t < m := by
    intro s t
    exact Nat.lt_succ_of_le ((single_le_sum (f := d s)
      (fun _ _ => Nat.zero_le _) (mem_univ t)).trans
        (single_le_sum (f := fun i => ∑ j, d i j) (fun _ _ => Nat.zero_le _) (mem_univ s)))
  have hp : (0:ℝ) < (m:ℝ) ^ Fintype.card S := by positivity
  refine ⟨(natCost d x - (natCost p a + natCost q b)) / (m:ℝ) ^ Fintype.card S,
    div_pos (sub_pos.mpr hgap) hp, ?_⟩
  intro n X A B _ _ _ _ _ _ C hx' ha' hb'
  apply (success_bound C hm hd h).trans
  apply Real.exp_le_exp.mpr
  rw [← neg_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  have h₁ := mono p ha'
  have h₂ := mono q hb'
  have h₃ := mono d hx'
  rw [scale] at h₁ h₂ h₃
  linarith

end TwoStage

#print axioms TwoStage.mono
#print axioms TwoStage.scale
#print axioms TwoStage.witness
#print axioms TwoStage.strong_converse
