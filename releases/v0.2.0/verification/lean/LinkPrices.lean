import Routes
import Scaling

/-! Coordinates of a separating functional give nonnegative first and second prices. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]

def cell (s : S) (t : T) : S → T → ℝ := fun i j => if i = s ∧ j = t then 1 else 0

theorem basis (x : S → T → ℝ) :
    ∑ s, ∑ t, x s t • cell s t = x := by
  funext i j
  simp [Finset.sum_apply, cell, ite_and, sum_ite_irrel]

def prices₁ (f : Usage S R T →L[ℝ] ℝ) (s : S) (r : R) := f (cell s r, 0)
def prices₂ (f : Usage S R T →L[ℝ] ℝ) (r : R) (t : T) := f (0, cell r t)

theorem value (f : Usage S R T →L[ℝ] ℝ) (l : Usage S R T) :
    f l = cost (prices₁ f) l.1 + cost (prices₂ f) l.2 := by
  have h : l = (∑ s, ∑ r, l.1 s r • (cell s r, (0 : R → T → ℝ))) +
      (∑ r, ∑ t, l.2 r t • ((0 : S → R → ℝ), cell r t)) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, basis]
  exact (congrArg f h).trans (by
    simp only [map_add, map_sum, map_smul, smul_eq_mul, cost, prices₁, prices₂, mul_comm])

omit [Fintype S] [Fintype R] [Fintype T] in
theorem price_pos {f : Usage S R T →L[ℝ] ℝ} {c : Usage S R T} {u : ℝ}
    (h : ∀ y ∈ Set.Iic c, f y < u) (x : Usage S R T) (hx : 0 ≤ x) : 0 ≤ f x := by
  by_contra! bad
  have h₀ := h c Set.self_mem_Iic
  let b := (u - f c) / (- f x)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h₀.le) (neg_nonneg.mpr bad.le)
  have hc : c - b • x ≤ c :=
    ⟨fun s r => sub_le_self _ (mul_nonneg hb (hx.1 s r)),
     fun r t => sub_le_self _ (mul_nonneg hb (hx.2 r t))⟩
  have h₁ := h (c - b • x) (Set.mem_Iic.mpr hc)
  rw [map_sub, map_smul, smul_eq_mul] at h₁
  have h₂ : b * (-f x) = u - f c := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr bad))
  linarith

omit [Fintype S] [Fintype R] [Fintype T] in
theorem nonneg {f : Usage S R T →L[ℝ] ℝ} {c : Usage S R T} {u : ℝ}
    (h : ∀ y ∈ Set.Iic c, f y < u) : 0 ≤ prices₁ f ∧ 0 ≤ prices₂ f := by
  have hc {I J : Type} (i : I) (j : J) : 0 ≤ cell i j := by
    intro a b
    change (0 : ℝ) ≤ _
    unfold cell
    split <;> simp
  exact ⟨fun s r => price_pos h _ ⟨hc s r, le_rfl⟩, fun r t => price_pos h _ ⟨le_rfl, hc r t⟩⟩

end TwoStage

#print axioms TwoStage.basis
#print axioms TwoStage.value
#print axioms TwoStage.price_pos
#print axioms TwoStage.nonneg
