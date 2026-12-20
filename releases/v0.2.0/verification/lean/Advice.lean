import Endpoint

noncomputable section
open scoped Classical
open Finset Real
namespace TwoStage
variable {S R T I : Type}
variable [Fintype S] [Fintype R] [Fintype T] [Fintype I] [Nonempty I]
variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
variable [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]

omit [Fintype R] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
  [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)] [Nonempty I] in
theorem cover (C : I → Attempt X A B) (h : ∀ w, ∃ i, works (C i) w) :
    1 ≤ ∑ i, success (C i) := by
  choose select win using h
  let f : Inputs X → Σ i, World (C i) := fun w => ⟨select w, w, win w⟩
  have hinj : Function.Injective f := by
    intro w z e
    exact congrArg (fun p : Σ i, World (C i) => p.2.val) e
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_sigma] at hc
  have hp : 0 < (Fintype.card (Inputs X) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold success
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
  exact_mod_cast hc

omit [Fintype R] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
  [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)] in
theorem best (C : I → Attempt X A B) (h : ∀ w, ∃ i, works (C i) w) :
    ∃ i, 1 / (Fintype.card I : ℝ) ≤ success (C i) := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  by_contra! bad
  have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => bad i)
  rw [sum_const, card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne'] at hh
  exact (not_lt_of_ge (cover C h)) hh

theorem advice (C : I → Attempt X A B) (h : ∀ w, ∃ i, works (C i) w) :
    Nonempty (PartialRouting (size X) (size A) (size B) (log (Fintype.card I))) := by
  obtain ⟨i,hi⟩ := best C h
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have he := log_le_log (one_div_pos.mpr hp) hi
  rw [one_div,log_inv] at he
  obtain ⟨P⟩ := sharp (C i) ((one_div_pos.mpr hp).trans_le hi)
  exact ⟨{ P with
    sender := fun s => (P.sender s).trans (neg_le.mp he)
    receiver := fun t => (P.receiver t).trans (neg_le.mp he) }⟩

omit [Nonempty I] in
theorem random_bound (C : I → Attempt X A B) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, p i * success (C i)) ≤ exp (-loss (size X) (size A) (size B)) := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (endpoint (C i)) (hp i)).trans ?_
  rw [← sum_mul, hs, one_mul]

end TwoStage
#print axioms TwoStage.cover
#print axioms TwoStage.best
#print axioms TwoStage.advice
#print axioms TwoStage.random_bound
