import Parity

/-! Independent repetitions of a noiseless code. Repeating the parity code gives equality
    in the endpoint bound at every block length. -/

noncomputable section
open scoped Classical
open Finset Real
namespace TwoStage
variable {S R T : Type}
variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}

/-- Use the same code separately at every position of a block. -/
def Attempt.repeat (n : ℕ) (C : Attempt X A B) :
    Attempt (fun s t => Fin n → X s t) (fun s r => Fin n → A s r) (fun r t => Fin n → B r t) where
  send s r w i := C.send s r fun t => w t i
  relay r t y i := C.relay r t fun s => y s i
  read t z s i := C.read t (fun r => z r i) s

theorem repeat_works (n : ℕ) (C : Attempt X A B) (w : Inputs fun s t => Fin n → X s t) :
    works (C.repeat n) w ↔ ∀ i, works C fun s t => w s t i := by
  constructor
  · intro h i t
    funext s
    exact congrFun (congrFun (h t) s) i
  · intro h t
    funext s i
    exact congrFun (h i t) s

variable [Fintype S] [Fintype T] [∀ s t, Fintype (X s t)]

theorem repeat_success (n : ℕ) (C : Attempt X A B) :
    success (C.repeat n) = success C ^ n := by
  let turn : (Inputs fun s t => Fin n → X s t) ≃ (Fin n → Inputs X) :=
    ⟨fun w i s t => w s t i, fun v s t i => v i s t, fun _ => rfl, fun _ => rfl⟩
  have h₁ : Fintype.card {w // works (C.repeat n) w} = Fintype.card {x // works C x} ^ n := by
    rw [Fintype.card_congr ((turn.subtypeEquiv (q := fun v => ∀ i, works C (v i))
      (repeat_works n C)).trans Equiv.subtypePiEquivPi), Fintype.card_fun, Fintype.card_fin]
  have h₂ : Fintype.card (Inputs fun s t => Fin n → X s t) = Fintype.card (Inputs X) ^ n := by
    rw [Fintype.card_congr turn, Fintype.card_fun, Fintype.card_fin]
  unfold success
  rw [h₁, h₂, div_pow]
  push_cast
  rfl

omit [Fintype S] [Fintype T] in
theorem repeat_size (n : ℕ) : size (fun s t => Fin n → X s t) = (n : ℝ) • size X := by
  funext s t
  simp only [size, Fintype.card_fun, Fintype.card_fin, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [log_pow]

end TwoStage

namespace TwoStage.Parity

/-- Equality in Theorem 3 at every block length, with one bit lost per use at
    every endpoint. -/
theorem sharpness_block (I : Type) [Fintype I] [Nonempty I] {n : ℕ} (hn : 0 < n) :
    loss (size fun s t => Fin n → X (I := I) s t) (size fun s t => Fin n → X (I := I) s t)
      (size fun s t => Fin n → B (I := I) s t) = n * log 2 ∧
    success ((code (I := I) 0).repeat n) =
      exp (-loss (size fun s t => Fin n → X (I := I) s t) (size fun s t => Fin n → X (I := I) s t)
        (size fun s t => Fin n → B (I := I) s t)) := by
  obtain ⟨h₁,h₂⟩ := sharpness I
  have hl : loss (size fun s t => Fin n → X (I := I) s t) (size fun s t => Fin n → X (I := I) s t)
      (size fun s t => Fin n → B (I := I) s t) = n * log 2 := by
    rw [repeat_size, repeat_size, loss_scale (by exact_mod_cast hn)
      (fun _ _ => size_nonneg _ _) (fun _ _ => size_nonneg _ _) (fun _ _ => size_nonneg _ _), h₁]
  refine ⟨hl, ?_⟩
  rw [hl, repeat_success, h₂, ← mul_neg, exp_nat_mul, exp_neg, exp_log (by norm_num), one_div]

end TwoStage.Parity

#print axioms TwoStage.repeat_works
#print axioms TwoStage.repeat_success
#print axioms TwoStage.repeat_size
#print axioms TwoStage.Parity.sharpness_block
