import Endpoint

/-! Rounding a path plan on the scale of a block, in units of c nats per symbol. -/
noncomputable section
open Finset
namespace TwoStage
variable {S R T : Type} [Fintype S] [Fintype R] [Fintype T]
variable {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}

def payload (P : Routing x a b) (n c : ℝ) (s : S) (t : T) (r : R) : ℕ :=
  ⌊n * P.flow s t r / c⌋₊

theorem round_budget [Nonempty R] (P : Routing x a b) {n c : ℝ} (hn : 0 ≤ n) (hc : 0 < c) :
    (∀ s r, ∑ t, (payload P n c s t r : ℝ) * c ≤ n * a s r) ∧
    (∀ r t, ∑ s, (payload P n c s t r : ℝ) * c ≤ n * b r t) ∧
    ∀ s t, n * x s t - ∑ r, (payload P n c s t r : ℝ) * c ∈
      Set.Ico 0 (Fintype.card R * c) := by
  have h (s : S) (t : T) (r : R) : (payload P n c s t r : ℝ) * c ≤ n * P.flow s t r :=
    (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg (mul_nonneg hn (P.nonnegative s t r)) hc.le))
  refine ⟨fun s r => ?_,fun r t => ?_,fun s t => ?_⟩
  · refine (sum_le_sum fun t _ => h s t r).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (P.first s r) hn
  · refine (sum_le_sum fun s _ => h s t r).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (P.second r t) hn
  · rw [← P.demand s t, mul_sum, ← sum_sub_distrib]
    refine ⟨sum_nonneg fun r _ => sub_nonneg.mpr (h s t r), ?_⟩
    have he : ∑ _r : R, c = Fintype.card R * c := by rw [sum_const, card_univ, nsmul_eq_mul]
    rw [← he]
    refine sum_lt_sum_of_nonempty univ_nonempty fun r _ => ?_
    have hh := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (n * P.flow s t r / c))
    unfold payload
    linarith

theorem total_at_source [Unique S] {g : ℝ} (P : PartialRouting x a b g) :
    (∑ s, ∑ t, P.lost s t) ≤ g := by
  simpa using P.sender default

theorem total_at_sink [Unique T] {g : ℝ} (P : PartialRouting x a b g) :
    (∑ s, ∑ t, P.lost s t) ≤ g := by
  rw [sum_comm]
  simpa using P.receiver default

end TwoStage
#print axioms TwoStage.round_budget
#print axioms TwoStage.total_at_source
#print axioms TwoStage.total_at_sink
