import Augment
import Probability

/-! Restrict the variables to the set of successful inputs, with the uniform law.
    They need not remain independent. Their joint log-cardinality is exact. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]
open Information Real

abbrev World (C : Attempt X A B) := {x // works C x}

def observation (C : Attempt X A B) : Diagram (World C) S R T where
  cell s t := Setoid.ker fun w => w.val s t
  first s r := Setoid.ker fun w => C.send s r (w.val s)
  second r t := Setoid.ker fun w => C.relay r t (fun s => C.send s r (w.val s))
  decode s t := by
    apply Setoid.le_def.mpr
    intro x y he
    have h := congrArg (C.read t) (funext ((relates _ x y).mp he))
    rw [x.property t, y.property t] at h
    exact congrFun h s

theorem encode (C : Attempt X A B) (s : S) (r : R) :
    (observation C).input s ≤ (observation C).first s r := by
  apply Setoid.le_def.mpr
  intro x y he
  exact congrArg (C.send s r) (funext ((relates _ x y).mp he))

theorem forward (C : Attempt X A B) (r : R) (t : T) :
    (observation C).received r ≤ (observation C).second r t := by
  apply Setoid.le_def.mpr
  intro x y he
  exact congrArg (C.relay r t) (funext ((relates _ x y).mp he))

theorem all_outputs (C : Attempt X A B) (t : T) :
    joint (observation C).row ≤ (observation C).output t := by
  apply le_joint
  intro r
  apply le_trans _ (forward C r t)
  exact le_joint fun s => (joint_le _ s).trans ((observation C).row_first s r)

theorem exact_rows (C : Attempt X A B) : joint (observation C).row = ⊥ := by
  apply le_bot_iff.mp
  apply Setoid.le_def.mpr
  intro x y he
  apply Subtype.ext
  funext s t
  exact (relates _ x y).mp ((relates _ x y).mp he s).2 t

variable [∀ s t, Fintype (X s t)] [∀ s t, Nonempty (X s t)]

omit [Fintype R] [∀ s t, Nonempty (X s t)] in
theorem populated (C : Attempt X A B) (h : 0 < success C) : Nonempty (World C) := by
  by_contra! he
  have hzero : Fintype.card (World C) = 0 := Fintype.card_eq_zero
  rw [success,hzero,Nat.cast_zero,zero_div] at h
  exact (lt_irrefl _ h)

theorem gap_success (C : Attempt X A B) (h : 0 < success C) :
    letI := populated C h
    letI : Law (World C) := uniform _
    (observation C).gap (size X) 0 0 = -log (success C) := by
  let := populated C h
  let : Law (World C) := uniform _
  change (observation C).gap (size X) 0 0 = -log (success C)
  have hp : (Fintype.card (World C) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : (Fintype.card (Inputs X) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx : log (Fintype.card (Inputs X)) = ∑ s, ∑ t, size X s t := by
    unfold Inputs
    rw [log_family]
    exact sum_congr rfl fun s _ => log_family (X s)
  have hz (t : T) : (observation C).penalty 0 t = 0 := by
    rw [Diagram.penalty, determined (all_outputs C t)]
    simp
  rw [Diagram.gap,exact_rows,exact_info,success, log_div hp hq,hx,neg_sub]
  simp [hz]

end TwoStage

#print axioms TwoStage.encode
#print axioms TwoStage.forward
#print axioms TwoStage.all_outputs
#print axioms TwoStage.exact_rows
#print axioms TwoStage.populated
#print axioms TwoStage.gap_success
