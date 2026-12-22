import Loss
import JointGap

noncomputable section
open scoped Classical
open Finset Real
namespace TwoStage
variable {S R T : Type} [Fintype S] [Fintype R] [Fintype T]
variable {x y : S → T → ℝ} {a a' : S → R → ℝ} {b b' : R → T → ℝ}

theorem cost_mono (d : S → T → ℝ) (hd : 0 ≤ d) (h : x ≤ y) :
    cost d x ≤ cost d y :=
  sum_le_sum fun s _ => sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h s t) (hd s t)

theorem cost_scale (d : S → T → ℝ) (n : ℝ) (x : S → T → ℝ) :
    cost d (n • x) = n * cost d x := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm n]

theorem reduce [Nonempty R] {n : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (h : n • x ≤ y)
    (ha : a' ≤ n • a) (hb : b' ≤ n • b) (P : Routing y a' b') : Nonempty (Routing x a b) := by
  apply route hx
  intro d p q hd hp hq hc
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, ← cost_scale, ← cost_scale, ← cost_scale]
  exact (cost_mono d hd h).trans ((P.test d p q hd hp hq hc).trans
    (add_le_add (cost_mono p hp ha) (cost_mono q hq hb)))

theorem scale_lower {n g : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (h : n • x ≤ y)
    (ha : a' ≤ n • a) (hb : b' ≤ n • b) (hg : 0 ≤ g)
    (P : PartialRouting y a' b' g) : n * loss x a b ≤ g := by
  rw [mul_comm, ← le_div_iff₀ hn]
  apply loss_le (div_nonneg hg hn.le)
  have e : g ≤ n * (g / n) := (mul_div_cancel₀ g hn.ne').symm.le
  have hi : incoming a' g ≤ n • incoming a (g / n) := by
    intro s r
    cases r
    · exact e
    · exact ha s _
  have ho : outgoing b' g ≤ n • outgoing b (g / n) := by
    intro r t
    cases r
    · exact e
    · exact hb _ t
  obtain ⟨Q⟩ := reduce hn hx h hi ho P.lift
  exact ⟨discard Q⟩

theorem loss_scale {n : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    loss (n • x) (n • a) (n • b) = n * loss x a b := by
  have hx' : 0 ≤ n • x := fun s t => mul_nonneg hn.le (hx s t)
  have ha' : 0 ≤ n • a := fun s r => mul_nonneg hn.le (ha s r)
  have hb' : 0 ≤ n • b := fun r t => mul_nonneg hn.le (hb r t)
  obtain ⟨hg,⟨P⟩⟩ := (minimum_loss hx ha hb).1
  obtain ⟨hg',⟨Q⟩⟩ := (minimum_loss hx' ha' hb').1
  refine le_antisymm ?_ (scale_lower hn hx le_rfl le_rfl le_rfl hg' Q)
  have h := scale_lower (inv_pos.mpr hn) hx'
    (inv_smul_smul₀ hn.ne' x).le (inv_smul_smul₀ hn.ne' a).ge
    (inv_smul_smul₀ hn.ne' b).ge hg P
  exact (inv_mul_le_iff₀ hn).mp h

variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
variable [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]

omit [Fintype R] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
  [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)] in
theorem success_le_one (C : Attempt X A B) : success C ≤ 1 := by
  have h : 0 < (Fintype.card (Inputs X) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [success, div_le_iff₀ h, one_mul]
  exact_mod_cast Fintype.card_le_of_injective (fun w : World C => w.val) Subtype.val_injective

theorem endpoint (C : Attempt X A B) :
    success C ≤ exp (-loss (size X) (size A) (size B)) := by
  by_cases h : 0 < success C
  · rw [← log_le_iff_le_exp h]
    have hg := neg_nonneg.mpr (log_nonpos h.le (success_le_one C))
    linarith [loss_le hg (sharp C h)]
  · exact (le_of_not_gt h).trans (exp_pos _).le

theorem endpoint_block (C : Attempt X A B) {n : ℝ} (hn : 0 < n) (hx : 0 ≤ x)
    (h : n • x ≤ size X) (ha : size A ≤ n • a) (hb : size B ≤ n • b) :
    success C ≤ exp (-(n * loss x a b)) := by
  by_cases hs : 0 < success C
  · rw [← log_le_iff_le_exp hs]
    obtain ⟨P⟩ := sharp C hs
    have hg := neg_nonneg.mpr (log_nonpos hs.le (success_le_one C))
    linarith [scale_lower hn hx h ha hb hg P]
  · exact (le_of_not_gt hs).trans (exp_pos _).le

end TwoStage

#print axioms TwoStage.cost_mono
#print axioms TwoStage.cost_scale
#print axioms TwoStage.reduce
#print axioms TwoStage.scale_lower
#print axioms TwoStage.loss_scale
#print axioms TwoStage.success_le_one
#print axioms TwoStage.endpoint
#print axioms TwoStage.endpoint_block
