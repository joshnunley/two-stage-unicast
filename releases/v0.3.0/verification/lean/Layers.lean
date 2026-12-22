import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! A two-stage network with arbitrary local maps. The three finite index sets can be
    distinct. Alphabets may also vary by ordered pair and by link. -/

namespace TwoStage

variable {S R T : Type}
variable (X : S → T → Type) (A : S → R → Type) (B : R → T → Type)

abbrev Samples := ∀ s, ℕ → ∀ t, X s t
abbrev Inputs := ∀ s t, X s t

structure Attempt where
  send : ∀ s r, (∀ t, X s t) → A s r
  relay : ∀ r t, (∀ s, A s r) → B r t
  read : ∀ t, (∀ r, B r t) → ∀ s, X s t

def Wins (U : Attempt X A B) (x : Inputs X) : Prop :=
  ∀ t, U.read t (fun r => U.relay r t (fun s => U.send s r (x s))) = fun s => x s t

structure Code extends Attempt X A B where
  correct : ∀ (x : Inputs X) t,
    read t (fun r => relay r t (fun s => send s r (x s))) = fun s => x s t

/-- One independent input symbol at each of the indicated positions. -/
abbrev Copies (d : S → T → ℕ) := ∀ s t, Fin (d s t) → X s t

def Prices (d : S → T → ℕ) (p : S → R → ℕ) (q : R → T → ℕ) : Prop :=
  ∀ s r t, d s t ≤ p s r + q r t

end TwoStage

#print axioms TwoStage.Attempt
#print axioms TwoStage.Wins
#print axioms TwoStage.Code
#print axioms TwoStage.Prices
