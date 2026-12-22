import Letters
import Endpoint

/-! Two-stage codes over independent noisy links, and the law of one experiment. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace TwoStage
open Channel

variable {S R T : Type}
variable {X : S → T → Type} {A Y : S → R → Type} {B Z : R → T → Type}

/-- Relays and sinks see the outputs of their incoming channels only. -/
structure NoisyCode (X : S → T → Type) (A Y : S → R → Type) (B Z : R → T → Type) where
  send : ∀ s r, (∀ t, X s t) → A s r
  relay : ∀ r t, (∀ s, Y s r) → B r t
  read : ∀ t, (∀ r, Z r t) → ∀ s, X s t

/-- Transition probabilities of every link. -/
structure Links (A Y : S → R → Type) (B Z : R → T → Type) where
  first : ∀ s r, A s r → Y s r → ℝ
  second : ∀ r t, B r t → Z r t → ℝ

/-- The messages, the outputs of the first links and the outputs of the second links. -/
abbrev Outcome (X : S → T → Type) (Y : S → R → Type) (Z : R → T → Type) :=
  Inputs X × (∀ s r, Y s r) × (∀ r t, Z r t)

def NoisyCode.wins (C : NoisyCode X A Y B Z) (ω : Outcome X Y Z) : Prop :=
  ∀ t, C.read t (fun r => ω.2.2 r t) = fun s => ω.1 s t

variable [Fintype S] [Fintype R] [Fintype T]

/-- Probability of an outcome for independent messages and independent links. -/
def weight (K : Links A Y B Z) (C : NoisyCode X A Y B Z) (μ : ∀ s t, X s t → ℝ)
    (ω : Outcome X Y Z) : ℝ :=
  (∏ s, ∏ t, μ s t (ω.1 s t)) *
    ((∏ s, ∏ r, K.first s r (C.send s r (ω.1 s)) (ω.2.1 s r)) *
      ∏ r, ∏ t, K.second r t (C.relay r t fun s => ω.2.1 s r) (ω.2.2 r t))

/-- Summing a product over all arrays, one entry at a time. -/
theorem sum_arrays {I J : Type} [Fintype I] [Fintype J] {F : I → J → Type}
    [∀ i j, Fintype (F i j)] (f : ∀ i j, F i j → ℝ) :
    ∑ z : ∀ i j, F i j, ∏ i, ∏ j, f i j (z i j) = ∏ i, ∏ j, ∑ b, f i j b := by
  have h (i : I) : ∏ j, ∑ b, f i j b = ∑ z : ∀ j, F i j, ∏ j, f i j (z j) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [h]
  rw [prod_univ_sum, Fintype.piFinset_univ]

variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ s r, Fintype (Y s r)]
variable [∀ r t, Fintype (B r t)] [∀ r t, Fintype (Z r t)]

structure Links.Valid (K : Links A Y B Z) : Prop where
  first : ∀ s r, IsChannel (K.first s r)
  second : ∀ r t, IsChannel (K.second r t)

structure Independent (μ : ∀ s t, X s t → ℝ) : Prop where
  nonneg : ∀ s t x, 0 ≤ μ s t x
  total : ∀ s t, ∑ x, μ s t x = 1

/-- Probability that every sink recovers its whole column. -/
def reliability (K : Links A Y B Z) (C : NoisyCode X A Y B Z) (μ : ∀ s t, X s t → ℝ) : ℝ :=
  ∑ ω with C.wins ω, weight K C μ ω

def flat (X : S → T → Type) [∀ s t, Fintype (X s t)] (s : S) (t : T) (_ : X s t) : ℝ :=
  (Fintype.card (X s t) : ℝ)⁻¹

/-- Joint success on independent uniform messages. -/
def noisySuccess (K : Links A Y B Z) (C : NoisyCode X A Y B Z) : ℝ := reliability K C (flat X)

variable {K : Links A Y B Z} {μ : ∀ s t, X s t → ℝ}

omit [∀ r t, Fintype (B r t)] [∀ s r, Fintype (A s r)] in
theorem weight_nonneg (hK : K.Valid) (hμ : Independent μ) (C : NoisyCode X A Y B Z)
    (ω : Outcome X Y Z) : 0 ≤ weight K C μ ω :=
  mul_nonneg (prod_nonneg fun s _ => prod_nonneg fun t _ => hμ.nonneg s t _)
    (mul_nonneg (prod_nonneg fun s _ => prod_nonneg fun r _ => (hK.first s r).nonneg _ _)
      (prod_nonneg fun r _ => prod_nonneg fun t _ => (hK.second r t).nonneg _ _))

omit [∀ r t, Fintype (B r t)] [∀ s r, Fintype (A s r)] in
theorem weight_total (hK : K.Valid) (hμ : Independent μ) (C : NoisyCode X A Y B Z) :
    ∑ ω, weight K C μ ω = 1 := by
  unfold weight
  simp_rw [Fintype.sum_prod_type, ← mul_sum]
  have h₂ (y : ∀ s r, Y s r) :
      ∑ z : ∀ r t, Z r t, ∏ r, ∏ t, K.second r t (C.relay r t fun s => y s r) (z r t) = 1 := by
    rw [sum_arrays (fun r t => K.second r t (C.relay r t fun s => y s r))]
    simp [(hK.second _ _).total]
  have h₁ (x : Inputs X) :
      ∑ y : ∀ s r, Y s r, ∏ s, ∏ r, K.first s r (C.send s r (x s)) (y s r) = 1 := by
    rw [sum_arrays (fun s r => K.first s r (C.send s r (x s)))]
    simp [(hK.first _ _).total]
  simp_rw [h₂, mul_one, h₁, mul_one]
  rw [sum_arrays μ]
  simp [hμ.total]

omit [∀ r t, Fintype (B r t)] [∀ s r, Fintype (A s r)] in
theorem reliability_nonneg (hK : K.Valid) (hμ : Independent μ) (C : NoisyCode X A Y B Z) :
    0 ≤ reliability K C μ := sum_nonneg fun ω _ => weight_nonneg hK hμ C ω

omit [∀ r t, Fintype (B r t)] [∀ s r, Fintype (A s r)] in
theorem reliability_le_one (hK : K.Valid) (hμ : Independent μ) (C : NoisyCode X A Y B Z) :
    reliability K C μ ≤ 1 := by
  rw [← weight_total hK hμ C]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => weight_nonneg hK hμ C ω

omit [Fintype S] [Fintype T] in
theorem flat_independent [∀ s t, Nonempty (X s t)] : Independent (flat X) where
  nonneg s t _ := by unfold flat; positivity
  total s t := by simp [flat]

end TwoStage

#print axioms TwoStage.NoisyCode
#print axioms TwoStage.weight
#print axioms TwoStage.sum_arrays
#print axioms TwoStage.weight_nonneg
#print axioms TwoStage.weight_total
#print axioms TwoStage.reliability_nonneg
#print axioms TwoStage.reliability_le_one
#print axioms TwoStage.flat_independent
