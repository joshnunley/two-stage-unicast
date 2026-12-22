import EntAlphabet
import Joint

/-! Cross entropy bounds conditional entropy. A predictor may use the class of
    the conditioning variable. Its total mass can be smaller than one. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type} [Fintype Ω] [Law Ω]
open Law

theorem predictor {β : Type} [Fintype β] (f : Ω → β) (U : Setoid Ω) (k : β → ℝ)
    (hk : ∀ y, 0 ≤ k y) (hs : ∑ y, k y ≤ 1) (z : Ω) :
    ∑ x ∈ block U z, prob x * (k (f x) / mass (Setoid.ker f ⊓ U) x) ≤ 1 := by
  calc
    _ = ∑ x ∈ block U z, ∑ y, if f x = y then
          k y * (prob x * (mass (Setoid.ker f ⊓ U) x)⁻¹) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_ite_eq, if_pos (mem_univ _)]
      ring
    _ = ∑ y, k y * ∑ x ∈ block U z, if f x = y then
          prob x * (mass (Setoid.ker f ⊓ U) x)⁻¹ else 0 := by
      rw [sum_comm]
      simp_rw [mul_sum, mul_ite, mul_zero]
    _ ≤ ∑ y, k y := by
      refine sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left ?_ (hk y)).trans (mul_one _).le
      by_cases h : ∃ w, f w = y
      · obtain ⟨w,rfl⟩ := h
        simpa only [Setoid.ker_def] using one_block (Setoid.ker f) U z w
      · push Not at h
        simp [h]
    _ ≤ 1 := hs

/-- The conditional form of Gibbs' inequality. -/
theorem gibbs {β : Type} [Fintype β] (f : Ω → β) (U : Setoid Ω) (k : Ω → β → ℝ)
    (hk : ∀ x y, 0 ≤ k x y) (hs : ∀ x, ∑ y, k x y ≤ 1) (hU : ∀ x z, U x z → k x = k z)
    (hp : ∀ x, 0 < prob x → 0 < k x (f x)) :
    given (Setoid.ker f) U ≤ -∑ x, prob x * log (k x (f x)) := by
  have hb : ∑ x, prob x * (mass U x * (k x (f x) / mass (Setoid.ker f ⊓ U) x)) ≤ 1 := by
    rw [rev_sum, ← total (Ω := Ω)]
    refine sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left ?_ (nonneg z)).trans (mul_one _).le
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
      (predictor f U (k z) (hk z) (hs z) z)
    rw [hU z x (in_block.mp hx)]
  have he := log_small _ (fun x hx => mul_pos (positive U hx)
    (div_pos (hp x hx) (positive (Setoid.ker f ⊓ U) hx))) hb
  have hq : ∑ x, prob x * log (mass U x * (k x (f x) / mass (Setoid.ker f ⊓ U) x)) =
      ∑ x, prob x * (log (mass U x) + (log (k x (f x)) - log (mass (Setoid.ker f ⊓ U) x))) := by
    refine sum_congr rfl fun x _ => ?_
    rcases (nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    · rw [log_mul (positive _ hx).ne' (div_pos (hp x hx) (positive _ hx)).ne',
        log_div (hp x hx).ne' (positive _ hx).ne']
  rw [hq, mean_add, mean_sub] at he
  unfold given H
  linarith

theorem given_top (a : Setoid Ω) : given a ⊤ = H a := by simp [given]

/-- Gibbs' inequality for a predictor that ignores all side information. -/
theorem gibbs_top {β : Type} [Fintype β] (f : Ω → β) (k : β → ℝ)
    (hk : ∀ y, 0 ≤ k y) (hs : ∑ y, k y ≤ 1) (hp : ∀ x, 0 < prob x → 0 < k (f x)) :
    H (Setoid.ker f) ≤ -∑ x, prob x * log (k (f x)) := by
  rw [← given_top]
  exact gibbs f ⊤ (fun _ => k) (fun _ => hk) (fun _ => hs) (fun _ _ _ => rfl) hp

end Information

#print axioms Information.predictor
#print axioms Information.gibbs
#print axioms Information.gibbs_top
