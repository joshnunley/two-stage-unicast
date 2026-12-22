import Reindex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Counting the independent inputs in the injection proves all integer price inequalities. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]

def size (X : S → T → Type) [∀ s t, Fintype (X s t)] (s : S) (t : T) : ℝ :=
  Real.log (Fintype.card (X s t))

def cost (p a : S → T → ℝ) := ∑ s, ∑ t, p s t * a s t

def natCost (p : S → T → ℕ) (a : S → T → ℝ) := cost (fun s t => (p s t : ℝ)) a

variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
variable [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]

omit [Fintype S] [Fintype T] in
theorem size_nonneg (s : S) (t : T) : 0 ≤ size X s t :=
  Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := X s t)))

theorem log_family {I : Type} [Fintype I] (F : I → Type) [∀ i, Fintype (F i)]
    [∀ i, Nonempty (F i)] :
    Real.log (Fintype.card (∀ i, F i)) = ∑ i, Real.log (Fintype.card (F i)) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  intro i _
  exact_mod_cast Fintype.card_ne_zero

theorem log_copies (X : S → T → Type) [∀ s t, Fintype (X s t)] [∀ s t, Nonempty (X s t)]
    (d : S → T → ℕ) :
    Real.log (Fintype.card (Copies X d)) = natCost d (size X) := by
  unfold Copies natCost cost size
  rw [log_family]
  apply sum_congr rfl
  intro s _
  rw [log_family]
  apply sum_congr rfl
  intro t _
  simp

theorem count (C : Code X A B) {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}
    (h : Prices d p q) : natCost d (size X) ≤ natCost p (size A) + natCost q (size B) := by
  let base : Inputs X := fun _ _ => Classical.arbitrary _
  have hc := Fintype.card_le_of_injective _ (inject C base h)
  rw [Fintype.card_prod] at hc
  have he := Real.log_le_log (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (Copies X d))
    (Nat.cast_le.mpr hc)
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero), log_copies,
    log_copies, log_copies] at he
  exact he

end TwoStage

#print axioms TwoStage.size_nonneg
#print axioms TwoStage.log_family
#print axioms TwoStage.log_copies
#print axioms TwoStage.count
