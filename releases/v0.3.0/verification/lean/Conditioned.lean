import Noisy
import JointGap

/-! Condition a noisy experiment on joint success. The conditioned law need not
    have independent messages or channels. Its likelihood identity is exact. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace TwoStage
open Channel Information

theorem mean_arrays {Ω I J : Type} [Fintype Ω] [Law Ω] [Fintype I] [Fintype J]
    (f : I → J → Ω → ℝ) :
    ∑ x, Law.prob x * ∑ i, ∑ j, f i j x = ∑ i, ∑ j, ∑ x, Law.prob x * f i j x := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

variable {S R T : Type}
variable {X : S → T → Type} {A Y : S → R → Type} {B Z : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (Y s r)] [∀ r t, Fintype (Z r t)]

/-- Successful outcomes of positive probability. -/
abbrev Recovered (K : Links A Y B Z) (C : NoisyCode X A Y B Z) :=
  {ω : Outcome X Y Z // C.wins ω ∧ 0 < weight K C (flat X) ω}

variable (K : Links A Y B Z) (C : NoisyCode X A Y B Z)

/-- What the nodes observe, as partitions of the successful outcomes. -/
def noisyDiagram : Diagram (Recovered K C) S R T where
  cell s t := Setoid.ker fun w => w.val.1 s t
  first s r := Setoid.ker fun w => w.val.2.1 s r
  second r t := Setoid.ker fun w => w.val.2.2 r t
  decode s t := by
    apply Setoid.le_def.mpr
    intro x y he
    have h := congrArg (C.read t) (funext ((relates _ x y).mp he))
    rw [x.property.1 t, y.property.1 t] at h
    exact congrFun h s

omit [(s : S) → (r : R) → Fintype (Y s r)] [(r : R) → (t : T) → Fintype (Z r t)] in
theorem input_send (s : S) (r : R) :
    (noisyDiagram K C).input s ≤ Setoid.ker fun w => C.send s r (w.val.1 s) := by
  apply Setoid.le_def.mpr
  intro x y he
  exact congrArg (C.send s r) (funext ((relates _ x y).mp he))

omit [(s : S) → (r : R) → Fintype (Y s r)] [(r : R) → (t : T) → Fintype (Z r t)] in
theorem received_relay (r : R) (t : T) :
    (noisyDiagram K C).received r ≤ Setoid.ker fun w => C.relay r t fun s => w.val.2.1 s r := by
  apply Setoid.le_def.mpr
  intro x y he
  exact congrArg (C.relay r t) (funext ((relates _ x y).mp he))

omit [(s : S) → (r : R) → Fintype (Y s r)] [(r : R) → (t : T) → Fintype (Z r t)] in
theorem observes_all :
    joint (noisyDiagram K C).output ⊓ joint (noisyDiagram K C).row = ⊥ := by
  apply le_bot_iff.mp
  apply Setoid.le_def.mpr
  rintro x y ⟨ho,hr⟩
  have hr' (s : S) := (relates _ x y).mp hr s
  apply Subtype.ext
  refine Prod.ext (funext fun s => funext fun t => (relates _ x y).mp (hr' s).2 t)
    (Prod.ext (funext fun s => funext fun r => (relates _ x y).mp (hr' s).1 r)
      (funext fun r => funext fun t => (relates _ x y).mp ((relates _ x y).mp ho t) r))

theorem sum_recovered (f : Outcome X Y Z → ℝ)
    (hf : ∀ ω, ¬ 0 < weight K C (flat X) ω → f ω = 0) :
    ∑ w : Recovered K C, f w.val = ∑ ω with C.wins ω, f ω := by
  rw [← sum_subtype (univ.filter fun ω => C.wins ω ∧ 0 < weight K C (flat X) ω) (by simp) f]
  refine sum_subset (fun ω h => ?_) fun ω h h' => hf ω fun hp => h' ?_
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2, hp⟩

variable [∀ s t, Nonempty (X s t)]

/-- The law of the experiment given joint success. -/
@[reducible] def recoveredLaw (hK : K.Valid) (h : 0 < noisySuccess K C) : Law (Recovered K C) where
  prob w := weight K C (flat X) w.val / noisySuccess K C
  nonneg w := div_nonneg w.property.2.le h.le
  total := by
    rw [← sum_div, sum_recovered K C (weight K C (flat X)) fun ω hω =>
      le_antisymm (not_lt.mp hω) (weight_nonneg hK flat_independent C ω)]
    exact div_self h.ne'

omit [∀ s r, Fintype (Y s r)] [∀ r t, Fintype (Z r t)] in
omit [∀ (s : S) (t : T), Nonempty (X s t)] in
theorem log_weight {ω : Outcome X Y Z} (h : 0 < weight K C (flat X) ω) :
    log (weight K C (flat X) ω) = -(∑ s, ∑ t, size X s t) +
      ((∑ s, ∑ r, log (K.first s r (C.send s r (ω.1 s)) (ω.2.1 s r))) +
        ∑ r, ∑ t, log (K.second r t (C.relay r t fun s => ω.2.1 s r) (ω.2.2 r t))) := by
  obtain ⟨h₀,h₁,h₂⟩ : (∏ s, ∏ t, flat X s t (ω.1 s t)) ≠ 0 ∧
      (∏ s, ∏ r, K.first s r (C.send s r (ω.1 s)) (ω.2.1 s r)) ≠ 0 ∧
      (∏ r, ∏ t, K.second r t (C.relay r t fun s => ω.2.1 s r) (ω.2.2 r t)) ≠ 0 := by
    have := h.ne'
    unfold weight at this
    simpa only [mul_ne_zero_iff] using this
  have hl {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) (hf : ∏ i, ∏ j, f i j ≠ 0) :
      log (∏ i, ∏ j, f i j) = ∑ i, ∑ j, log (f i j) := by
    rw [log_prod fun i _ => prod_ne_zero_iff.mp hf i (mem_univ i)]
    exact sum_congr rfl fun i _ => log_prod fun j _ =>
      prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hf i (mem_univ i)) j (mem_univ j)
  unfold weight
  rw [log_mul h₀ (mul_ne_zero h₁ h₂), log_mul h₁ h₂, hl _ h₀, hl _ h₁, hl _ h₂]
  congr 1
  simp only [flat, log_inv, sum_neg_distrib, size]

omit [(s : S) → (r : R) → Fintype (Y s r)] [(r : R) → (t : T) → Fintype (Z r t)]
  [∀ (s : S) (t : T), Nonempty (X s t)] in
/-- Positive weight uses only transitions of positive probability. -/
theorem weight_links {ω : Outcome X Y Z} (h : 0 < weight K C (flat X) ω) :
    (∀ s r, K.first s r (C.send s r (ω.1 s)) (ω.2.1 s r) ≠ 0) ∧
    ∀ r t, K.second r t (C.relay r t fun s => ω.2.1 s r) (ω.2.2 r t) ≠ 0 := by
  have := h.ne'
  unfold weight at this
  simp only [mul_ne_zero_iff, prod_ne_zero_iff] at this
  exact ⟨fun s r => this.2.1 s (mem_univ s) r (mem_univ r),
    fun r t => this.2.2 r (mem_univ r) t (mem_univ t)⟩

end TwoStage

#print axioms TwoStage.noisyDiagram
#print axioms TwoStage.observes_all
#print axioms TwoStage.sum_recovered
#print axioms TwoStage.recoveredLaw
#print axioms TwoStage.log_weight
#print axioms TwoStage.weight_links
