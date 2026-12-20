import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.BigOperators

/-! Elementary finite averaging, including resampling a single coordinate. -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Rectangles

variable {I : Type} {Y : I → Type} {W : Type} [Fintype W]

def flag (p : Prop) : ℝ := if p then 1 else 0

theorem flag_pos (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> simp

theorem flag_count (P : W → Prop) :
    (𝔼 w, flag (P w)) = (Fintype.card {w // P w} : ℝ) / Fintype.card W := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_subtype]
  unfold flag
  rw [sum_boole]

theorem all_choices (P : W → Prop) (m : ℕ) :
    (𝔼 w, flag (P w)) ^ m = 𝔼 v : Fin m → W, flag (∀ j, P (v j)) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, sum_pow', Fintype.piFinset_univ]
  apply congrArg (fun a : ℝ => a / (Fintype.card W : ℝ) ^ m)
  apply sum_congr rfl
  intro v _
  simp [flag, prod_boole]

theorem mean_pow [Nonempty W] (f : W → ℝ) (hf : ∀ w, 0 ≤ f w) (m : ℕ) (hm : 1 ≤ m) :
    (𝔼 w, f w) ^ m ≤ 𝔼 w, (f w) ^ m := by
  have hc : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ m) := by
    simpa using (convexOn_rpow (p := (m:ℝ)) (by exact_mod_cast hm))
  have hj := h.map_sum_le (t := univ) (p := f) (w := fun _ => (Fintype.card W : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr hc.le)
    (by simp [hc.ne']) (fun w _ => hf w)
  simpa only [Fintype.expect_eq_sum_div_card, smul_eq_mul, ← mul_sum,
    div_eq_inv_mul] using hj

def swap (i : I) (w : (∀ i, Y i) × Y i) : (∀ i, Y i) × Y i :=
  (Function.update w.1 i w.2, w.1 i)

theorem swap_swap (i : I) : Function.Involutive (swap (Y := Y) i) := by
  intro w
  simp [swap]

variable [Fintype I] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]

theorem refresh (i : I) (f : (∀ i, Y i) → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 y : Y i, f (Function.update w i y) := by
  let e : ((∀ i, Y i) × Y i) ≃ ((∀ i, Y i) × Y i) :=
    ⟨swap i, swap i, swap_swap i, swap_swap i⟩
  have h := Fintype.expect_equiv e
    (fun p => f (Function.update p.1 i p.2)) (fun p => f p.1) (fun p => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at h
  simpa using h.symm

end Rectangles

#print axioms Rectangles.flag_pos
#print axioms Rectangles.flag_count
#print axioms Rectangles.all_choices
#print axioms Rectangles.mean_pow
#print axioms Rectangles.swap_swap
#print axioms Rectangles.refresh
