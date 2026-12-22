import Advice
import Mathlib.Data.ZMod.Basic

/-! Every nonempty number of pairs can lose one bit at every endpoint
while joint recovery succeeds with probability one half. -/
noncomputable section
open scoped Classical
open Finset Real
namespace TwoStage.Parity
variable {I : Type} [Fintype I]

def Bit (p : Prop) := {z : ZMod 2 // ¬p → z = 0}
instance (p : Prop) : Fintype (Bit p) := by unfold Bit; infer_instance
instance (p : Prop) : Nonempty (Bit p) := ⟨⟨0,fun _ => rfl⟩⟩

def bit (p : Prop) (z : ZMod 2) : Bit p :=
  ⟨if p then z else 0,fun h => if_neg h⟩

theorem card_yes {p : Prop} (h : p) : Fintype.card (Bit p) = 2 := by
  let e : Bit p ≃ ZMod 2 := {
    toFun := fun x => x.val
    invFun := bit p
    left_inv := fun x => Subtype.ext (if_pos h)
    right_inv := fun _ => if_pos h }
  rw [Fintype.card_congr e, ZMod.card]

theorem card_no {p : Prop} (h : ¬p) : Fintype.card (Bit p) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨bit p 0,fun x =>
    Subtype.ext ((x.property h).trans ((bit p 0).property h).symm)⟩

def X (i j : I) := Bit (i = j)
def B (i j : I) := Bit (i ≠ j)
instance (i j : I) : Fintype (X i j) := inferInstanceAs (Fintype (Bit (i = j)))
instance (i j : I) : Fintype (B i j) := inferInstanceAs (Fintype (Bit (i ≠ j)))
instance (i j : I) : Nonempty (X i j) := inferInstanceAs (Nonempty (Bit (i = j)))
instance (i j : I) : Nonempty (B i j) := inferInstanceAs (Nonempty (Bit (i ≠ j)))

def code (c : ZMod 2) : Attempt (X (I := I)) X B where
  send s r w := bit (s = r) (w s).val
  relay r t y := bit (r ≠ t) (y r).val
  read t z s := bit (s = t) (c - ∑ r, (z r).val)

theorem win (w : Inputs (X (I := I))) :
    works (code (∑ i, (w i i).val)) w := by
  intro t
  funext s
  apply Subtype.ext
  by_cases hs : s = t
  · subst s
    change (bit (t = t) ((∑ i, (w i i).val) -
      ∑ r, (bit (r ≠ t) (bit (r = r) (w r r).val).val).val)).val = (w t t).val
    simp only [bit, if_true, ne_eq]
    rw [sub_eq_iff_eq_add]
    conv_lhs => rw [← add_sum_erase _ (fun i => (w i i).val) (mem_univ t)]
    congr 1
    rw [← sum_filter]
    congr 1
    ext i
    simp
  · exact (if_neg hs : (if s = t then _ else (0 : ZMod 2)) = _).trans
      ((w s t).property hs).symm

theorem forced {g : ℝ}
    (P : PartialRouting (size (X (I := I))) (size X) (size B) g) (s : I) :
    P.lost s s = log 2 := by
  have zero (r : I) : P.plan.flow s s r = 0 := by
    apply le_antisymm _ (P.plan.nonnegative s s r)
    by_cases h : s = r
    · subst r
      have hh := P.plan.second s s
      rw [size, show Fintype.card (B s s) = 1 from card_no (not_not.mpr rfl),
        Nat.cast_one, log_one] at hh
      exact (single_le_sum (f := fun i => P.plan.flow i s s)
        (fun i _ => P.plan.nonnegative i s s) (mem_univ s)).trans hh
    · have hh := P.plan.first s r
      rw [size, show Fintype.card (X s r) = 1 from card_no h, Nat.cast_one, log_one] at hh
      exact (single_le_sum (f := fun j => P.plan.flow s j r)
        (fun j _ => P.plan.nonnegative s j r) (mem_univ s)).trans hh
  have h := P.plan.demand s s
  simp only [zero, sum_const_zero, Pi.sub_apply, size,
    show Fintype.card (X s s) = 2 from card_yes rfl, Nat.cast_ofNat] at h
  exact (sub_eq_zero.mp h.symm).symm

variable [Nonempty I]

theorem lower {g : ℝ}
    (P : PartialRouting (size (X (I := I))) (size X) (size B) g) : log 2 ≤ g := by
  let s := Classical.arbitrary I
  rw [← forced P s]
  exact (single_le_sum (f := P.lost s) (fun t _ => P.pos s t) (mem_univ s)).trans (P.sender s)

theorem sharpness (I : Type) [Fintype I] [Nonempty I] :
    loss (size (X (I := I))) (size X) (size B) = log 2 ∧
    success (code (I := I) 0) = 1 / 2 := by
  have h : ∀ w : Inputs (X (I := I)), ∃ c, works (code c) w := fun w => ⟨_,win w⟩
  have hu := advice code h
  rw [ZMod.card, Nat.cast_ofNat] at hu
  have hl := minimum_loss (x := size (X (I := I))) (a := size X) (b := size B)
    (fun _ _ => size_nonneg _ _) (fun _ _ => size_nonneg _ _) (fun _ _ => size_nonneg _ _)
  obtain ⟨P⟩ := hl.1.2
  have he := le_antisymm (loss_le (log_nonneg (by norm_num)) hu) (lower P)
  have upper (c : ZMod 2) : success (code (I := I) c) ≤ 1 / 2 := by
    have hh := endpoint (code (I := I) c)
    rwa [he,exp_neg,exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at hh
  have hh := cover code h
  have hu' : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu',sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hh
  exact ⟨he,le_antisymm (upper 0) (by linarith [upper 1])⟩

end TwoStage.Parity
#print axioms TwoStage.Parity.card_yes
#print axioms TwoStage.Parity.card_no
#print axioms TwoStage.Parity.win
#print axioms TwoStage.Parity.forced
#print axioms TwoStage.Parity.lower
#print axioms TwoStage.Parity.sharpness
