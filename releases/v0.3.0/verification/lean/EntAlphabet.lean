import Entropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The entropy bound by the log alphabet size, the usual formula in terms of
    the distribution of a random variable, and the values at full information. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type} [Fintype Ω] [Law Ω]
open Law

/-- The distribution of a random variable with finitely many values. -/
def dist {Y : Type} (f : Ω → Y) (y : Y) : ℝ := ∑ x with f x = y, prob x

theorem mass_ker {Y : Type} (f : Ω → Y) (x : Ω) : mass (Setoid.ker f) x = dist f (f x) := by
  unfold mass dist
  refine sum_congr ?_ fun _ _ => rfl
  ext y
  simp [Setoid.ker_def, eq_comm]

theorem dist_nonneg {Y : Type} (f : Ω → Y) (y : Y) : 0 ≤ dist f y :=
  sum_nonneg fun x _ => nonneg x

theorem dist_pos {Y : Type} (f : Ω → Y) {x : Ω} (h : 0 < prob x) : 0 < dist f (f x) :=
  mass_ker f x ▸ positive (Setoid.ker f) h

theorem dist_zero {Y : Type} (f : Ω → Y) {y : Y} (h : ∀ x, f x = y → prob x = 0) :
    dist f y = 0 := sum_eq_zero fun x hx => h x (mem_filter.mp hx).2

/-- Averages of a function of f, in terms of the distribution of f. -/
theorem mean_dist {Y : Type} [Fintype Y] (f : Ω → Y) (g : Y → ℝ) :
    ∑ x, prob x * g (f x) = ∑ y, dist f y * g y := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun x _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  rw [dist, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem dist_total {Y : Type} [Fintype Y] (f : Ω → Y) : ∑ y, dist f y = 1 := by
  simpa [total] using (mean_dist f (fun _ => 1)).symm

/-- H agrees with the Shannon entropy of the distribution of the observed value. -/
theorem shannon {Y : Type} [Fintype Y] (f : Ω → Y) :
    H (Setoid.ker f) = ∑ y, negMulLog (dist f y) := by
  unfold H
  simp_rw [mass_ker]
  rw [mean_dist f (fun y => log (dist f y)), ← sum_neg_distrib]
  exact sum_congr rfl fun y _ => by rw [negMulLog]; ring

theorem log_card {Y : Type} [Fintype Y] [Nonempty Y] (f : Ω → Y) :
    H (Setoid.ker f) ≤ log (Fintype.card Y) := by
  have hm : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos {x : Ω} (hx : 0 < prob x) := positive (Setoid.ker f) hx
  have h := log_small (fun x => (Fintype.card Y : ℝ)⁻¹ * (mass (Setoid.ker f) x)⁻¹)
    (fun x hx => mul_pos (inv_pos.mpr hm) (inv_pos.mpr (hpos hx))) (by
      simp_rw [mass_ker]
      rw [mean_dist f (fun y => (Fintype.card Y : ℝ)⁻¹ * (dist f y)⁻¹)]
      calc
        _ ≤ ∑ _ : Y, (Fintype.card Y : ℝ)⁻¹ := by
          refine sum_le_sum fun y _ => ?_
          rw [mul_left_comm]
          exact (mul_le_mul_of_nonneg_left mul_inv_le_one (inv_pos.mpr hm).le).trans (mul_one _).le
        _ = 1 := by simp)
  have hs : ∑ x, prob x * log ((Fintype.card Y : ℝ)⁻¹ * (mass (Setoid.ker f) x)⁻¹) =
      ∑ x, prob x * (-log (Fintype.card Y) - log (mass (Setoid.ker f) x)) := by
    refine sum_congr rfl fun x _ => ?_
    rcases (nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    · rw [log_mul (inv_pos.mpr hm).ne' (inv_pos.mpr (hpos hx)).ne', log_inv, log_inv]; ring
  rw [hs, mean_sub, ← sum_mul, total] at h
  unfold H
  linarith

theorem mass_bot (x : Ω) : mass ⊥ x = prob x := by
  have h : block (⊥ : Setoid Ω) x = {x} := by
    ext y
    rw [in_block,mem_singleton]
    exact (eq_comm (a := x) (b := y))
  simp [mass, h]

/-- Full information is the Shannon entropy of the law itself. -/
theorem full_info : H (⊥ : Setoid Ω) = -∑ x : Ω, prob x * log (prob x) := by
  simp only [H, mass_bot]

omit [Law Ω] in
theorem exact_info [Nonempty Ω] : @H Ω _ (uniform Ω) ⊥ = log (Fintype.card Ω) := by
  let _ : Law Ω := uniform Ω
  rw [full_info]
  change -∑ x : Ω, (Fintype.card Ω : ℝ)⁻¹ * log ((Fintype.card Ω : ℝ)⁻¹) = _
  rw [← sum_mul, show ∑ _ : Ω, (Fintype.card Ω : ℝ)⁻¹ = 1 from (uniform Ω).total, log_inv]
  ring

end Information

#print axioms Information.mass_ker
#print axioms Information.dist_pos
#print axioms Information.dist_zero
#print axioms Information.mean_dist
#print axioms Information.dist_total
#print axioms Information.shannon
#print axioms Information.log_card
#print axioms Information.full_info
#print axioms Information.exact_info
