import Informed
import Conditioned

/-! Theorem 5 for codes over noisy links. The law of the experiment is the product of
    the laws of the source rows and the transition probabilities of the links. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real

/-- If every term is at most its bound and the totals agree, every bound is attained. -/
theorem tight {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i)
    (hs : ∑ i, g i ≤ ∑ i, f i) (i : I) : g i ≤ f i := by
  have := single_le_sum (f := fun i => g i - f i) (fun i _ => sub_nonneg.mpr (h i)) (mem_univ i)
  rw [sum_sub_distrib] at this
  linarith

namespace Information
variable {Ω : Type}

theorem joint_ker {I : Type} [Fintype I] {F : I → Type} (f : ∀ i, Ω → F i) :
    joint (fun i => Setoid.ker (f i)) = Setoid.ker fun ω i => f i ω := by
  refine le_antisymm (Setoid.le_def.mpr fun {x y} h => ?_) (le_joint fun i => ?_)
  · exact funext ((relates _ x y).mp h)
  · exact Setoid.le_def.mpr fun {x y} h => congrFun h i

theorem ker_pair {A B : Type} (f : Ω → A) (g : Ω → B) :
    Setoid.ker f ⊓ Setoid.ker g = Setoid.ker fun ω => (f ω, g ω) := by
  refine le_antisymm (Setoid.le_def.mpr fun {x y} h => ?_) (le_inf ?_ ?_)
  · exact Prod.ext h.1 h.2
  · exact Setoid.le_def.mpr fun {x y} h => congrArg Prod.fst h
  · exact Setoid.le_def.mpr fun {x y} h => congrArg Prod.snd h

variable [Fintype Ω] [Law Ω]
open Law

/-- Joint law of two observations. -/
def pair {A B : Type} (f : Ω → A) (g : Ω → B) (a : A) (b : B) : ℝ :=
  dist (fun ω => (f ω, g ω)) (a,b)

variable {A B : Type} [Fintype A] [Fintype B]

theorem pair_law (f : Ω → A) (g : Ω → B) : Channel.IsLaw (pair f g) where
  nonneg a b := dist_nonneg _ _
  total := by
    rw [← dist_total (fun ω => (f ω, g ω)), Fintype.sum_prod_type]
    rfl

omit [Fintype A] in
theorem pair_row (f : Ω → A) (g : Ω → B) (a : A) : Channel.row (pair f g) a = dist f a := by
  unfold Channel.row pair dist
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : f ω = a <;> simp [h]

omit [Fintype B] in
theorem pair_col (f : Ω → A) (g : Ω → B) (b : B) : Channel.col (pair f g) b = dist g b := by
  unfold Channel.col pair dist
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : g ω = b <;> simp [h]

/-- Mutual information of two observations in terms of entropies of partitions. -/
theorem pair_info (f : Ω → A) (g : Ω → B) : Channel.info (pair f g) =
    H (Setoid.ker g) - given (Setoid.ker g) (Setoid.ker f) := by
  unfold given
  rw [inf_comm, ker_pair, shannon, shannon, shannon, Fintype.sum_prod_type]
  unfold Channel.info Channel.out Channel.noise
  simp_rw [pair_row, pair_col]
  rfl

theorem pair_info' (f : Ω → A) (g : Ω → B) : Channel.info (pair f g) =
    H (Setoid.ker f) - given (Setoid.ker f) (Setoid.ker g) := by
  rw [pair_info]
  unfold given
  rw [inf_comm]
  ring

end Information

namespace TwoStage
open Channel Information

variable {S R T : Type}
variable {X : S → T → Type} {A Y : S → R → Type} {B Z : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (Y s r)] [∀ r t, Fintype (Z r t)]

/-- Probability of an outcome when the rows of messages are independent with laws ν. -/
def rowWeight (K : Links A Y B Z) (C : NoisyCode X A Y B Z) (ν : ∀ s, (∀ t, X s t) → ℝ)
    (ω : Outcome X Y Z) : ℝ :=
  (∏ s, ν s (ω.1 s)) *
    ((∏ s, ∏ r, K.first s r (C.send s r (ω.1 s)) (ω.2.1 s r)) *
      ∏ r, ∏ t, K.second r t (C.relay r t fun s => ω.2.1 s r) (ω.2.2 r t))

/-- One law for each row of messages. -/
structure RowLaws (ν : ∀ s, (∀ t, X s t) → ℝ) : Prop where
  nonneg : ∀ s x, 0 ≤ ν s x
  total : ∀ s, ∑ x, ν s x = 1

variable {K : Links A Y B Z} {ν : ∀ s, (∀ t, X s t) → ℝ}
variable [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]

/-- The law of messages and link outputs. -/
@[reducible] def experimentLaw (hK : K.Valid) (C : NoisyCode X A Y B Z) (hν : RowLaws ν) :
    Law (Outcome X Y Z) where
  prob := rowWeight K C ν
  nonneg ω := mul_nonneg (prod_nonneg fun s _ => hν.nonneg s _)
    (mul_nonneg (prod_nonneg fun s _ => prod_nonneg fun r _ => (hK.first s r).nonneg _ _)
      (prod_nonneg fun r _ => prod_nonneg fun t _ => (hK.second r t).nonneg _ _))
  total := by
    unfold rowWeight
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
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) ν]
    simp [hν.total]

/-- What the nodes observe, as partitions of the outcomes. -/
def observations (X : S → T → Type) (Y : S → R → Type) (Z : R → T → Type) :
    Experiment (Outcome X Y Z) S R T where
  cell s t := Setoid.ker fun ω => ω.1 s t
  first s r := Setoid.ker fun ω => ω.2.1 s r
  second r t := Setoid.ker fun ω => ω.2.2 r t

omit [Fintype S] [Fintype R] [∀ s t, Fintype (X s t)] [∀ s r, Fintype (Y s r)]
  [∀ r t, Fintype (Z r t)] in
theorem observed_input (s : S) :
    (observations X Y Z).input s = Setoid.ker fun ω => ω.1 s :=
  joint_ker fun t (ω : Outcome X Y Z) => ω.1 s t

omit [Fintype R] [Fintype T] [∀ s t, Fintype (X s t)] [∀ s r, Fintype (Y s r)]
  [∀ r t, Fintype (Z r t)] in
theorem observed_received (r : R) :
    (observations X Y Z).received r = Setoid.ker fun ω s => ω.2.1 s r :=
  joint_ker fun s (ω : Outcome X Y Z) => ω.2.1 s r

omit [∀ s t, Fintype (X s t)] [∀ s r, Fintype (Y s r)] [∀ r t, Fintype (Z r t)] in
theorem observed_all :
    joint (observations X Y Z).output ⊓ joint (observations X Y Z).row = ⊥ := by
  apply le_bot_iff.mp
  apply Setoid.le_def.mpr
  rintro x y ⟨ho,hr⟩
  have hr' (s : S) := (relates _ x y).mp hr s
  refine Prod.ext (funext fun s => funext fun t => (relates _ x y).mp (hr' s).2 t)
    (Prod.ext (funext fun s => funext fun r => (relates _ x y).mp (hr' s).1 r)
      (funext fun r => funext fun t => (relates _ x y).mp ((relates _ x y).mp ho t) r))

/-- Mutual information between input and output of each first link. -/
def firstShare [Law (Outcome X Y Z)] (C : NoisyCode X A Y B Z) (s : S) (r : R) : ℝ :=
  info (pair (fun ω : Outcome X Y Z => C.send s r (ω.1 s)) fun ω => ω.2.1 s r)

/-- Mutual information between input and output of each second link. -/
def secondShare [Law (Outcome X Y Z)] (C : NoisyCode X A Y B Z) (r : R) (t : T) : ℝ :=
  info (pair (fun ω : Outcome X Y Z => C.relay r t fun s => ω.2.1 s r) fun ω => ω.2.2 r t)

/-- Mean negative log probabilities of the rows and of the transitions. -/
def rowCost [Law (Outcome X Y Z)] (ν : ∀ s, (∀ t, X s t) → ℝ) (s : S) : ℝ :=
  -∑ ω : Outcome X Y Z, Law.prob ω * log (ν s (ω.1 s))
def firstCost [Law (Outcome X Y Z)] (K : Links A Y B Z) (C : NoisyCode X A Y B Z)
    (s : S) (r : R) : ℝ :=
  -∑ ω : Outcome X Y Z, Law.prob ω * log (K.first s r (C.send s r (ω.1 s)) (ω.2.1 s r))
def secondCost [Law (Outcome X Y Z)] (K : Links A Y B Z) (C : NoisyCode X A Y B Z)
    (r : R) (t : T) : ℝ :=
  -∑ ω : Outcome X Y Z,
    Law.prob ω * log (K.second r t (C.relay r t fun s => ω.2.1 s r) (ω.2.2 r t))

omit [(s : S) → (t : T) → Fintype (X s t)] [(s : S) → (r : R) → Fintype (Y s r)]
  [(r : R) → (t : T) → Fintype (Z r t)] [(s : S) → (r : R) → Fintype (A s r)]
  [(r : R) → (t : T) → Fintype (B r t)] in
theorem row_positive {C : NoisyCode X A Y B Z} {ω : Outcome X Y Z}
    (h : rowWeight K C ν ω ≠ 0) :
    (∀ s, ν s (ω.1 s) ≠ 0) ∧
    (∀ s r, K.first s r (C.send s r (ω.1 s)) (ω.2.1 s r) ≠ 0) ∧
    ∀ r t, K.second r t (C.relay r t fun s => ω.2.1 s r) (ω.2.2 r t) ≠ 0 := by
  unfold rowWeight at h
  simp only [mul_ne_zero_iff, prod_ne_zero_iff] at h
  exact ⟨fun s => h.1 s (mem_univ s), fun s r => h.2.1 s (mem_univ s) r (mem_univ r),
    fun r t => h.2.2 r (mem_univ r) t (mem_univ t)⟩

omit [(s : S) → (r : R) → Fintype (A s r)] [(r : R) → (t : T) → Fintype (B r t)] in
/-- The entropy of the whole experiment is the sum of its costs. -/
theorem experiment_entropy (hK : K.Valid) (C : NoisyCode X A Y B Z) (hν : RowLaws ν) :
    letI : Law (Outcome X Y Z) := experimentLaw hK C hν
    H (⊥ : Setoid (Outcome X Y Z)) =
      (∑ s, rowCost (Y := Y) (Z := Z) ν s) + ((∑ s, ∑ r, firstCost K C s r) +
        ∑ r, ∑ t, secondCost K C r t) := by
  let : Law (Outcome X Y Z) := experimentLaw hK C hν
  have hp (ω : Outcome X Y Z) : Law.prob ω * log (Law.prob ω) = Law.prob ω *
      ((∑ s, log (ν s (ω.1 s))) +
        ((∑ s, ∑ r, log (K.first s r (C.send s r (ω.1 s)) (ω.2.1 s r))) +
        ∑ r, ∑ t, log (K.second r t (C.relay r t fun s => ω.2.1 s r) (ω.2.2 r t)))) := by
    by_cases h : Law.prob ω = 0
    · rw [h, zero_mul, zero_mul]
    · congr 1
      have h' : rowWeight K C ν ω ≠ 0 := h
      obtain ⟨h₀,h₁,h₂⟩ := row_positive h'
      change log (rowWeight K C ν ω) = _
      have hd {I J : Type} [Fintype I] [Fintype J] {f : I → J → ℝ} (hf : ∀ i j, f i j ≠ 0) :
          ∏ i, ∏ j, f i j ≠ 0 ∧ log (∏ i, ∏ j, f i j) = ∑ i, ∑ j, log (f i j) := by
        have hi (i : I) : ∏ j, f i j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hf i j
        refine ⟨prod_ne_zero_iff.mpr fun i _ => hi i, ?_⟩
        rw [log_prod fun i _ => hi i]
        exact sum_congr rfl fun i _ => log_prod fun j _ => hf i j
      unfold rowWeight
      rw [log_mul (prod_ne_zero_iff.mpr fun s _ => h₀ s) (mul_ne_zero (hd h₁).1 (hd h₂).1),
        log_mul (hd h₁).1 (hd h₂).1, (hd h₁).2, (hd h₂).2, log_prod fun s _ => h₀ s]
  rw [full_info]
  simp_rw [hp]
  rw [mean_add, mean_add, mean_arrays, mean_arrays]
  have hr : ∑ ω : Outcome X Y Z, Law.prob ω * ∑ s, log (ν s (ω.1 s)) =
      ∑ s, ∑ ω : Outcome X Y Z, Law.prob ω * log (ν s (ω.1 s)) := by
    simp_rw [mul_sum]
    exact sum_comm
  rw [hr]
  simp only [rowCost, firstCost, secondCost, sum_neg_distrib]
  ring

omit [(s : S) → (r : R) → Fintype (A s r)] [(r : R) → (t : T) → Fintype (B r t)] in
/-- Every entropy bound for the experiment is attained, because the costs add up exactly. -/
theorem experiment_tight (hK : K.Valid) (C : NoisyCode X A Y B Z) (hν : RowLaws ν) :
    letI : Law (Outcome X Y Z) := experimentLaw hK C hν
    let W := observations X Y Z
    (∑ s, H (W.row s) ≤ H (joint W.row)) ∧
    (∀ s, H (W.input s) = rowCost (Y := Y) (Z := Z) ν s) ∧
    (∀ s r, given (W.first s r) (Setoid.ker fun ω => C.send s r (ω.1 s)) ≤ firstCost K C s r) ∧
    (∀ r t, given (W.second r t) (Setoid.ker fun ω => C.relay r t fun s => ω.2.1 s r) ≤
      secondCost K C r t) ∧
    (∀ s, ∑ r, firstCost K C s r ≤ given (joint (W.first s)) (W.input s)) ∧
    ∀ t, ∑ r, secondCost K C r t ≤ given (W.output t) (joint W.row) := by
  let : Law (Outcome X Y Z) := experimentLaw hK C hν
  intro W
  have hpos {ω : Outcome X Y Z} (h : 0 < Law.prob ω) : rowWeight K C ν ω ≠ 0 := h.ne'
  -- Gibbs' inequality for each part
  have h₀ (s : S) : H (W.input s) ≤ rowCost (Y := Y) (Z := Z) ν s := by
    rw [observed_input]
    exact gibbs_top (fun ω : Outcome X Y Z => ω.1 s) (ν s) (hν.nonneg s) (hν.total s).le
      fun ω h => (hν.nonneg s _).lt_of_ne' ((row_positive (hpos h)).1 s)
  have h₁ (s : S) (r : R) : given (W.first s r)
      (Setoid.ker fun ω => C.send s r (ω.1 s)) ≤ firstCost K C s r :=
    gibbs (fun ω : Outcome X Y Z => ω.2.1 s r) _ (fun ω => K.first s r (C.send s r (ω.1 s)))
      (fun ω => (hK.first s r).nonneg _) (fun ω => ((hK.first s r).total _).le)
      (fun x z h => congrArg (K.first s r) h)
      fun ω h => ((hK.first s r).nonneg _ _).lt_of_ne' ((row_positive (hpos h)).2.1 s r)
  have h₂ (r : R) (t : T) : given (W.second r t)
      (Setoid.ker fun ω => C.relay r t fun s => ω.2.1 s r) ≤ secondCost K C r t :=
    gibbs (fun ω : Outcome X Y Z => ω.2.2 r t) _
      (fun ω => K.second r t (C.relay r t fun s => ω.2.1 s r))
      (fun ω => (hK.second r t).nonneg _) (fun ω => ((hK.second r t).total _).le)
      (fun x z h => congrArg (K.second r t) h)
      fun ω h => ((hK.second r t).nonneg _ _).lt_of_ne' ((row_positive (hpos h)).2.2 r t)
  have hi (s : S) (r : R) :
      W.input s ≤ Setoid.ker fun ω => C.send s r (ω.1 s) := by
    rw [observed_input]
    exact Setoid.le_def.mpr fun {x y} h => congrArg (C.send s r) h
  have ho (r : R) (t : T) :
      W.received r ≤ Setoid.ker fun ω => C.relay r t fun s => ω.2.1 s r := by
    rw [observed_received]
    exact Setoid.le_def.mpr fun {x y} h => congrArg (C.relay r t) h
  have h₁' (s : S) : given (joint (W.first s)) (W.input s) ≤ ∑ r, firstCost K C s r :=
    (upper _ _).trans (sum_le_sum fun r _ => (drop _ (hi s r)).trans (h₁ s r))
  have h₂' (t : T) : given (W.output t) (joint W.row) ≤ ∑ r, secondCost K C r t :=
    (upper _ _).trans (sum_le_sum fun r _ => (drop _ ((le_joint fun s =>
      (joint_le W.row s).trans (W.row_first s r)).trans (ho r t))).trans (h₂ r t))
  have hrow (s : S) : H (W.row s) = H (W.input s) + given (joint (W.first s)) (W.input s) := by
    unfold Experiment.row given
    ring
  have hrow' (s : S) : H (W.row s) ≤ rowCost (Y := Y) (Z := Z) ν s + ∑ r, firstCost K C s r :=
    (hrow s).le.trans (add_le_add (h₀ s) (h₁' s))
  have hall : (∑ s, rowCost (Y := Y) (Z := Z) ν s) + ((∑ s, ∑ r, firstCost K C s r) +
      ∑ r, ∑ t, secondCost K C r t) = H (joint W.row) + given (joint W.output) (joint W.row) := by
    rw [← experiment_entropy hK C hν, ← observed_all]
    unfold given
    ring
  rw [sum_comm (s := (univ : Finset R)), ← add_assoc, ← sum_add_distrib] at hall
  have hout := upper W.output (joint W.row)
  have hout' := sum_le_sum fun t (_ : t ∈ univ) => h₂' t
  have hsub := subadd W.row
  have hsum := sum_le_sum fun s (_ : s ∈ univ) => hrow' s
  have a₁ (s : S) : rowCost (Y := Y) (Z := Z) ν s + ∑ r, firstCost K C s r ≤ H (W.row s) :=
    tight hrow' (by linarith) s
  have a₂ (t : T) : ∑ r, secondCost K C r t ≤ given (W.output t) (joint W.row) :=
    tight h₂' (by linarith) t
  refine ⟨by linarith, fun s => le_antisymm (h₀ s) ?_, h₁, h₂, fun s => ?_, a₂⟩
  · linarith [a₁ s, hrow s, h₁' s]
  · linarith [a₁ s, hrow s, h₀ s]

/-- The experiment satisfies the hypotheses of the entropy argument, with the actual
    mutual informations of the links as budgets. -/
theorem experiment_independent (hK : K.Valid) (C : NoisyCode X A Y B Z) (hν : RowLaws ν) :
    letI : Law (Outcome X Y Z) := experimentLaw hK C hν
    (observations X Y Z).Independent (firstCost K C) (firstShare C) (secondCost K C)
      (secondShare C) := by
  let : Law (Outcome X Y Z) := experimentLaw hK C hν
  obtain ⟨h,_,h₁,h₂,h₃,h₄⟩ := experiment_tight hK C hν
  refine ⟨h, fun s r => (drop _ ?_).trans (h₁ s r), fun r t => (drop _ ?_).trans (h₂ r t),
    h₃, h₄, fun s r => ?_, fun r t => ?_, fun s r => info_nonneg (pair_law _ _),
    fun r t => info_nonneg (pair_law _ _)⟩
  · rw [observed_input]
    exact Setoid.le_def.mpr fun {x y} h => congrArg (C.send s r) h
  · rw [observed_received]
    exact Setoid.le_def.mpr fun {x y} h => congrArg (C.relay r t) h
  · rw [firstShare, pair_info]
    exact sub_le_iff_le_add.mp (sub_le_sub_left (h₁ s r) _)
  · rw [secondShare, pair_info]
    exact sub_le_iff_le_add.mp (sub_le_sub_left (h₂ r t) _)

/-- Theorem 5. For independent rows of messages with any laws, in any order of the messages,
    the conditional mutual informations between a message and the observations at its sink
    given the earlier messages can be routed. The link budgets are the mutual informations
    between the inputs and outputs of the links. Correct decoding is not assumed. -/
theorem information_routing [Nonempty R] (hK : K.Valid) (C : NoisyCode X A Y B Z)
    (hν : RowLaws ν) {ρ : S × T → ℕ} (hρ : Function.Injective ρ) :
    letI : Law (Outcome X Y Z) := experimentLaw hK C hν
    Nonempty (Routing ((observations X Y Z).gain ρ) (firstShare C) (secondShare C)) := by
  let : Law (Outcome X Y Z) := experimentLaw hK C hν
  exact (experiment_independent hK C hν).routing hρ

/-- Mutual information between a message and its estimate at the sink. -/
def recovered [Law (Outcome X Y Z)] (C : NoisyCode X A Y B Z) (s : S) (t : T) : ℝ :=
  info (pair (fun ω : Outcome X Y Z => ω.1 s t) fun ω => C.read t (fun r => ω.2.2 r t) s)

omit [Fintype S] in
/-- The row laws of independent messages. -/
theorem cell_laws {μ : ∀ s t, X s t → ℝ} (hμ : Independent μ) :
    RowLaws fun s (x : ∀ t, X s t) => ∏ t, μ s t (x t) where
  nonneg s x := prod_nonneg fun t _ => hμ.nonneg s t _
  total s := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) (μ s)]
    simp [hμ.total]

omit [(s : S) → (r : R) → Fintype (A s r)] [(r : R) → (t : T) → Fintype (B r t)] in
/-- Independent messages stay independent in the experiment. -/
theorem cells_additive {μ : ∀ s t, X s t → ℝ} (hμ : Independent μ) (hK : K.Valid)
    (C : NoisyCode X A Y B Z) :
    letI : Law (Outcome X Y Z) := experimentLaw hK C (cell_laws hμ)
    ∑ c : S × T, H ((observations X Y Z).cell c.1 c.2) ≤
      H (joint fun c : S × T => (observations X Y Z).cell c.1 c.2) := by
  let : Law (Outcome X Y Z) := experimentLaw hK C (cell_laws hμ)
  obtain ⟨h,h₀,-⟩ := experiment_tight hK C (cell_laws hμ)
  set W := observations X Y Z
  have hpos {ω : Outcome X Y Z} (h : 0 < Law.prob ω) :
      rowWeight K C (fun s x => ∏ t, μ s t (x t)) ω ≠ 0 := h.ne'
  have hne {ω : Outcome X Y Z} (h : 0 < Law.prob ω) (s : S) (t : T) : μ s t (ω.1 s t) ≠ 0 :=
    prod_ne_zero_iff.mp ((row_positive (hpos h)).1 s) t (mem_univ t)
  have hc (s : S) (t : T) : H (W.cell s t) ≤
      -∑ ω : Outcome X Y Z, Law.prob ω * log (μ s t (ω.1 s t)) :=
    gibbs_top (fun ω : Outcome X Y Z => ω.1 s t) (μ s t) (hμ.nonneg s t) (hμ.total s t).le
      fun ω h => (hμ.nonneg s t _).lt_of_ne' (hne h s t)
  have hr (s : S) : ∑ t, H (W.cell s t) ≤ H (W.input s) := by
    rw [h₀ s]
    refine (sum_le_sum fun t _ => hc s t).trans (le_of_eq ?_)
    rw [sum_neg_distrib, rowCost, sum_comm]
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum]
    rcases (Law.nonneg ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [log_prod fun t _ => hne h s t]
  have hm := tc_mono (f := W.row) (g := W.input) fun s => inf_le_right
  have hj : joint W.input = joint fun c : S × T => W.cell c.1 c.2 := by
    refine le_antisymm (le_joint fun c => (joint_le _ c.1).trans (joint_le _ c.2)) ?_
    exact le_joint fun s => le_joint fun t => joint_le (fun c : S × T => W.cell c.1 c.2) (s,t)
  rw [Fintype.sum_prod_type, ← hj]
  unfold TC at hm
  linarith [sum_le_sum fun s (_ : s ∈ univ) => hr s]

/-- For independent messages the mutual informations between the messages and their
    estimates can be routed within the mutual informations of the links. -/
theorem estimate_routing [Nonempty R] {μ : ∀ s t, X s t → ℝ} (hμ : Independent μ)
    (hK : K.Valid) (C : NoisyCode X A Y B Z) :
    letI : Law (Outcome X Y Z) := experimentLaw hK C (cell_laws hμ)
    Nonempty (Routing (recovered C) (firstShare C) (secondShare C)) := by
  let : Law (Outcome X Y Z) := experimentLaw hK C (cell_laws hμ)
  let ρ : S × T → ℕ := fun c => Fintype.equivFin (S × T) c
  have hρ : Function.Injective ρ := fun c c' h =>
    (Fintype.equivFin (S × T)).injective (Fin.ext h)
  obtain ⟨P⟩ := information_routing hK C (cell_laws hμ) hρ
  have hc := cells_additive hμ hK C
  set W := observations X Y Z
  have hle : recovered C ≤ W.gain ρ := by
    intro s t
    have h₁ : H (W.cell s t) ≤ given (W.cell s t) (W.earlier ρ (s,t)) := by
      have hv : others (fun c : S × T => W.cell c.1 c.2) (s,t) ≤ W.earlier ρ (s,t) :=
        Finset.le_inf fun c hc => other_le (fun c : S × T => W.cell c.1 c.2)
          fun e => (mem_filter.mp hc).2.ne (congrArg ρ e.symm)
      have := independent_left (split_rows hc (s,t)) hv
      unfold given
      linarith
    have h₂ : given (W.cell s t) (W.earlier ρ (s,t) ⊓ W.output t) ≤ given (W.cell s t)
        (Setoid.ker fun ω => C.read t (fun r => ω.2.2 r t) s) := by
      refine drop _ (inf_le_right.trans (Setoid.le_def.mpr fun {x y} h => ?_))
      exact congrArg (fun z => C.read t z s) (funext ((relates _ x y).mp h))
    unfold recovered Experiment.gain
    rw [pair_info']
    exact sub_le_sub h₁ h₂
  exact reduce one_pos (fun s t => info_nonneg (pair_law _ _)) (by simpa using hle)
    (by simp) (by simp) P

/-- Messages and noiseless transmissions, as partitions of the inputs. -/
def transmissions (C : Attempt X A B) : Experiment (Inputs X) S R T where
  cell s t := Setoid.ker fun x => x s t
  first s r := Setoid.ker fun x => C.send s r (x s)
  second r t := Setoid.ker fun x => C.relay r t fun s => C.send s r (x s)

/-- The law of the inputs for independent rows. -/
@[reducible] def inputLaw (hν : RowLaws ν) : Law (Inputs X) where
  prob x := ∏ s, ν s (x s)
  nonneg x := prod_nonneg fun s _ => hν.nonneg s _
  total := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) ν]
    simp [hν.total]

omit [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)] in
/-- Theorem 5 for noiseless links, with the entropies of the transmissions as budgets. -/
theorem noiseless_routing [Nonempty R] (C : Attempt X A B) (hν : RowLaws ν)
    {ρ : S × T → ℕ} (hρ : Function.Injective ρ) :
    letI : Law (Inputs X) := inputLaw hν
    let W := transmissions C
    Nonempty (Routing (W.gain ρ) (fun s r => H (W.first s r)) fun r t => H (W.second r t)) := by
  let : Law (Inputs X) := inputLaw hν
  intro W
  have hin (s : S) : W.input s = Setoid.ker fun x : Inputs X => x s :=
    joint_ker fun t (x : Inputs X) => x s t
  have hi (s : S) (r : R) : W.input s ≤ W.first s r := by
    rw [hin]
    exact Setoid.le_def.mpr fun {x y} h => congrArg (C.send s r) h
  have ho (r : R) (t : T) : W.received r ≤ W.second r t := by
    have : W.received r = Setoid.ker fun (x : Inputs X) s => C.send s r (x s) :=
      joint_ker fun s (x : Inputs X) => C.send s r (x s)
    rw [this]
    exact Setoid.le_def.mpr fun {x y} h => congrArg (C.relay r t) h
  have hrow (s : S) : W.row s = W.input s := inf_eq_right.mpr (le_joint (hi s))
  refine Experiment.Independent.routing (m := 0) (l := 0) ⟨?_, fun s r => (determined (hi s r)).le,
    fun r t => (determined (ho r t)).le, fun s => ?_, fun t => ?_, fun s r => ?_, fun r t => ?_,
    fun s r => nonnegative _, fun r t => nonnegative _⟩ hρ
  · have hb : joint W.row = ⊥ := by
      refine le_bot_iff.mp (Setoid.le_def.mpr fun {x y} h => funext fun s => ?_)
      have := (relates _ x y).mp h s
      rw [hrow, hin] at this
      exact this
    have hne {x : Inputs X} (h : 0 < Law.prob x) (s : S) : ν s (x s) ≠ 0 :=
      prod_ne_zero_iff.mp (show ∏ s, ν s (x s) ≠ 0 from h.ne') s (mem_univ s)
    rw [hb, full_info]
    calc
      _ ≤ ∑ s, -∑ x : Inputs X, Law.prob x * log (ν s (x s)) := by
        refine sum_le_sum fun s _ => ?_
        rw [hrow, hin]
        exact gibbs_top (fun x : Inputs X => x s) (ν s) (hν.nonneg s) (hν.total s).le
          fun x h => (hν.nonneg s _).lt_of_ne' (hne h s)
      _ = _ := by
        rw [sum_neg_distrib, sum_comm]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum]
        rcases (Law.nonneg x).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · rw [← log_prod fun s _ => hne h s]
          rfl
  · simpa using positive_given _ _
  · simpa using positive_given _ _
  · simp
  · simp

end TwoStage

#print axioms Information.pair_info
#print axioms TwoStage.noiseless_routing
#print axioms TwoStage.experimentLaw
#print axioms TwoStage.experiment_entropy
#print axioms TwoStage.experiment_tight
#print axioms TwoStage.experiment_independent
#print axioms TwoStage.information_routing
#print axioms TwoStage.cells_additive
#print axioms TwoStage.estimate_routing
