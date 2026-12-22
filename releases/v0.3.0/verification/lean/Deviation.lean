import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Exponential decay of a one-sided deviation for independent letters. -/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Real Filter
namespace Channel
variable {Ω : Type} [Fintype Ω]

/-- A small positive tilt of a law whose mean is negative. -/
theorem tilt (Q g : Ω → ℝ) (ht : ∑ w, Q w = 1) (h : ∑ w, Q w * g w < 0) :
    ∃ t : ℝ, 0 < t ∧ ∑ w, Q w * exp (t * g w) < 1 := by
  let φ : ℝ → ℝ := fun t => ∑ w, Q w * exp (t * g w)
  have hd : HasDerivAt φ (∑ w, Q w * g w) 0 := by
    have he (w : Ω) : HasDerivAt (fun t : ℝ => Q w * exp (t * g w)) (Q w * g w) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (g w)).exp).const_mul (Q w))
      simpa using this
    exact HasDerivAt.fun_sum fun w _ => he w
  have h0 : φ 0 = 1 := by simp [φ, ht]
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually (gt_mem_nhds h)
  have hs' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) < 0 :=
    hs.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  obtain ⟨t,ht₁,ht₂⟩ := (hs'.and self_mem_nhdsWithin).exists
  refine ⟨t,ht₂,?_⟩
  rw [zero_add, h0, smul_eq_mul] at ht₁
  have := (mul_neg_iff.mp ht₁).resolve_right fun h => absurd (inv_pos.mpr ht₂) (not_lt.mpr h.1.le)
  change φ t < 1
  linarith [this.2]

theorem sum_words (n : ℕ) (f : Ω → ℝ) :
    ∑ w : Fin n → Ω, ∏ i, f (w i) = (∑ x, f x) ^ n := by
  rw [sum_pow', Fintype.piFinset_univ]

/-- The probability that an average exceeds a level above its mean decays geometrically. -/
theorem deviation (Q f : Ω → ℝ) (hQ : ∀ w, 0 ≤ Q w) (ht : ∑ w, Q w = 1) {c : ℝ}
    (h : ∑ w, Q w * f w < c) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ n : ℕ,
      ∑ w : Fin n → Ω with n * c ≤ ∑ i, f (w i), ∏ i, Q (w i) ≤ θ ^ n := by
  obtain ⟨t,ht₀,ht₁⟩ := tilt Q (fun w => f w - c) ht (by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht]
    linarith)
  refine ⟨_, sum_nonneg fun w _ => mul_nonneg (hQ w) (exp_pos _).le, ht₁, fun n => ?_⟩
  rw [← sum_words, sum_filter]
  refine sum_le_sum fun w _ => ?_
  have hp : 0 ≤ ∏ i, Q (w i) := prod_nonneg fun i _ => hQ _
  split
  · rename_i hw
    rw [prod_mul_distrib, ← exp_sum]
    refine le_mul_of_one_le_right hp (one_le_exp ?_)
    rw [← mul_sum, sum_sub_distrib]
    refine mul_nonneg ht₀.le (sub_nonneg.mpr ?_)
    simpa using hw
  · exact prod_nonneg fun i _ => mul_nonneg (hQ _) (exp_pos _).le

end Channel

#print axioms Channel.tilt
#print axioms Channel.sum_words
#print axioms Channel.deviation
