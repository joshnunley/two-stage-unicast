import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Joint laws of the input and output of one finite channel use. The divergence
    is measured against the channel driven by the input marginal of the law. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Channel
variable {A B : Type} [Fintype A] [Fintype B]

structure IsChannel (W : A → B → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ W a b
  total : ∀ a, ∑ b, W a b = 1

structure IsLaw (Q : A → B → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ Q a b
  total : ∑ a, ∑ b, Q a b = 1

/-- Only transitions of positive probability are used. -/
def Supported (Q W : A → B → ℝ) : Prop := ∀ a b, W a b = 0 → Q a b = 0

def row (Q : A → B → ℝ) (a : A) := ∑ b, Q a b
def col (Q : A → B → ℝ) (b : B) := ∑ a, Q a b

/-- Conditional entropy of the output given the input. -/
def noise (Q : A → B → ℝ) := (∑ a, ∑ b, negMulLog (Q a b)) - ∑ a, negMulLog (row Q a)

/-- Entropy of the output. -/
def out (Q : A → B → ℝ) := ∑ b, negMulLog (col Q b)

/-- Mutual information of input and output. -/
def info (Q : A → B → ℝ) := out Q - noise Q

/-- Relative entropy of Q from its input marginal followed by W, for supported Q.
    See `kl_eq` for the usual formula. -/
def kl (Q W : A → B → ℝ) := (∑ a, ∑ b, Q a b * -log (W a b)) - noise Q

variable {Q W : A → B → ℝ}

theorem row_nonneg (h : IsLaw Q) (a : A) : 0 ≤ row Q a := sum_nonneg fun b _ => h.nonneg a b
theorem col_nonneg (h : IsLaw Q) (b : B) : 0 ≤ col Q b := sum_nonneg fun a _ => h.nonneg a b

theorem le_row (h : IsLaw Q) (a : A) (b : B) : Q a b ≤ row Q a :=
  single_le_sum (f := Q a) (fun b _ => h.nonneg a b) (mem_univ b)

theorem le_col (h : IsLaw Q) (a : A) (b : B) : Q a b ≤ col Q b :=
  single_le_sum (f := fun a => Q a b) (fun a _ => h.nonneg a b) (mem_univ a)

theorem col_total (h : IsLaw Q) : ∑ b, col Q b = 1 := by
  unfold col
  rw [sum_comm]
  exact h.total

theorem noise_eq (h : IsLaw Q) :
    noise Q = -∑ a, ∑ b, Q a b * log (Q a b / row Q a) := by
  have hr (a : A) : negMulLog (row Q a) = -∑ b, Q a b * log (row Q a) := by
    rw [← sum_mul, negMulLog]
    change _ = -(row Q a * _)
    ring
  unfold noise
  simp_rw [hr]
  rw [← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sub_neg_eq_add, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases (h.nonneg a b).eq_or_lt with hq | hq
  · simp [← hq]
  · rw [log_div hq.ne' (hq.trans_le (le_row h a b)).ne', negMulLog]
    ring

theorem out_eq : out Q = -∑ a, ∑ b, Q a b * log (col Q b) := by
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [negMulLog]
  change _ = -(col Q b * _)
  ring

theorem kl_eq (h : IsLaw Q) (hs : Supported Q W) :
    kl Q W = ∑ a, ∑ b, Q a b * log (Q a b / (row Q a * W a b)) := by
  rw [kl, noise_eq h, sub_neg_eq_add, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases (h.nonneg a b).eq_or_lt with hq | hq
  · simp [← hq]
  · have hw : W a b ≠ 0 := fun e => hq.ne' (hs a b e)
    have hr := (hq.trans_le (le_row h a b)).ne'
    rw [log_div hq.ne' hr, log_div hq.ne' (mul_ne_zero hr hw), log_mul hr hw]
    ring

theorem info_kl : info Q = kl Q (fun _ b => col Q b) := by
  unfold info kl
  rw [out_eq]
  simp only [mul_neg, sum_neg_distrib]

theorem supported_col (h : IsLaw Q) : Supported Q (fun _ b => col Q b) :=
  fun a b e => le_antisymm ((le_col h a b).trans e.le) (h.nonneg a b)

theorem info_eq (h : IsLaw Q) :
    info Q = ∑ a, ∑ b, Q a b * log (Q a b / (row Q a * col Q b)) := by
  rw [info_kl, kl_eq h (supported_col h)]

open InformationTheory in
/-- Divergence as a sum of nonnegative terms. -/
theorem kl_sum (h : IsLaw Q) (hW : ∀ a, ∑ b, W a b = 1) (hs : Supported Q W) :
    kl Q W = ∑ a, ∑ b, row Q a * W a b * klFun (Q a b / (row Q a * W a b)) := by
  have hz : ∑ a, ∑ b, (row Q a * W a b - Q a b) = 0 := by
    simp_rw [sum_sub_distrib, ← mul_sum, hW, mul_one]
    exact sub_self _
  rw [kl_eq h hs, ← add_zero (∑ a, ∑ b, _), ← hz, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hv : row Q a * W a b = 0
  · have hq : Q a b = 0 := by
      rcases mul_eq_zero.mp hv with e | e
      · exact le_antisymm ((le_row h a b).trans e.le) (h.nonneg a b)
      · exact hs a b e
    simp [hv, hq]
  · generalize row Q a * W a b = v at hv ⊢
    have e : v * (Q a b / v) = Q a b := mul_div_cancel₀ _ hv
    rw [klFun]
    linear_combination (1 - log (Q a b / v)) * e

theorem kl_nonneg (h : IsLaw Q) (hW : IsChannel W) (hs : Supported Q W) : 0 ≤ kl Q W := by
  rw [kl_sum h hW.total hs]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
    have hv := mul_nonneg (row_nonneg h a) (hW.nonneg a b)
    mul_nonneg hv (InformationTheory.klFun_nonneg (_root_.div_nonneg (h.nonneg a b) hv))

/-- Zero divergence means that the law comes from the channel itself. -/
theorem kl_zero (h : IsLaw Q) (hW : IsChannel W) (hs : Supported Q W) (hd : kl Q W = 0)
    (a : A) (b : B) : Q a b = row Q a * W a b := by
  have hv (a : A) (b : B) := mul_nonneg (row_nonneg h a) (hW.nonneg a b)
  have ht (a : A) (b : B) := mul_nonneg (hv a b)
    (InformationTheory.klFun_nonneg (_root_.div_nonneg (h.nonneg a b) (hv a b)))
  rw [kl_sum h hW.total hs, sum_eq_zero_iff_of_nonneg
    (fun a _ => sum_nonneg fun b _ => ht a b)] at hd
  have he := (sum_eq_zero_iff_of_nonneg (fun b _ => ht a b)).mp (hd a (mem_univ a)) b (mem_univ b)
  rcases mul_eq_zero.mp he with e | e
  · rw [e]
    rcases mul_eq_zero.mp e with e | e
    · exact le_antisymm ((le_row h a b).trans e.le) (h.nonneg a b)
    · exact hs a b e
  · have hq := (InformationTheory.klFun_eq_zero_iff
      (_root_.div_nonneg (h.nonneg a b) (hv a b))).mp e
    exact (div_eq_one_iff_eq fun e => by simp [e] at hq).mp hq

theorem info_nonneg (h : IsLaw Q) : 0 ≤ info Q := by
  rw [info_kl]
  exact kl_nonneg h ⟨fun _ b => col_nonneg h b, fun _ => col_total h⟩ (supported_col h)

/-! Continuity, used to attain the minimum in the exponent. -/

theorem continuous_noise : Continuous (noise : (A → B → ℝ) → ℝ) := by
  unfold noise row
  refine Continuous.sub ?_ ?_
  · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_negMulLog.comp (by fun_prop)
  · exact continuous_finsetSum _ fun a _ => continuous_negMulLog.comp (by fun_prop)

theorem continuous_info : Continuous (info : (A → B → ℝ) → ℝ) := by
  refine Continuous.sub ?_ continuous_noise
  unfold out col
  exact continuous_finsetSum _ fun b _ => continuous_negMulLog.comp (by fun_prop)

theorem continuous_kl (W : A → B → ℝ) : Continuous (fun Q : A → B → ℝ => kl Q W) := by
  refine Continuous.sub ?_ continuous_noise
  fun_prop

/-- The allowed joint laws form a compact set. -/
theorem compact_laws (W : A → B → ℝ) : IsCompact {Q | IsLaw Q ∧ Supported Q W} := by
  have hbox : IsCompact (Set.Icc (0 : A → B → ℝ) 1) := isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have he : {Q : A → B → ℝ | IsLaw Q ∧ Supported Q W} =
        (⋂ a, ⋂ b, {Q | 0 ≤ Q a b}) ∩ {Q | ∑ a, ∑ b, Q a b = 1} ∩
          ⋂ a, ⋂ b, ⋂ (_ : W a b = 0), {Q | Q a b = 0} := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.1.nonneg,h.1.total⟩,h.2⟩, fun h => ⟨⟨h.1.1,h.1.2⟩,h.2⟩⟩
    rw [he]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
  · rintro Q ⟨h,_⟩
    refine ⟨h.nonneg, fun a b => ?_⟩
    exact (le_row h a b).trans ((single_le_sum (f := row Q)
      (fun a _ => row_nonneg h a) (mem_univ a)).trans h.total.le)

end Channel

#print axioms Channel.IsChannel
#print axioms Channel.IsLaw
#print axioms Channel.noise_eq
#print axioms Channel.out_eq
#print axioms Channel.kl_eq
#print axioms Channel.info_eq
#print axioms Channel.kl_sum
#print axioms Channel.kl_nonneg
#print axioms Channel.kl_zero
#print axioms Channel.info_nonneg
#print axioms Channel.continuous_info
#print axioms Channel.continuous_kl
#print axioms Channel.compact_laws
