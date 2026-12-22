import Block

/-! The exponent for noisy links. The minimum over joint laws is attained,
    and it is positive outside the routing region at the Shannon capacities. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace TwoStage
open Channel Information

variable {S R T : Type}
variable {X : S → T → Type} {A Y : S → R → Type} {B Z : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ s r, Fintype (Y s r)]
variable [∀ r t, Fintype (B r t)] [∀ r t, Fintype (Z r t)]

/-- The right side of (9), per channel use. -/
def exponent (K : Links A Y B Z) (r : S → T → ℝ) : ℝ := sInf (objective K r '' Allowed K)

variable {K : Links A Y B Z} {r : S → T → ℝ}

omit [Fintype S] [Fintype R] [Fintype T] in
theorem compact_allowed (K : Links A Y B Z) : IsCompact (Allowed K) := by
  have h₁ : IsCompact {Q : ∀ s r, A s r → Y s r → ℝ |
      ∀ s r, IsLaw (Q s r) ∧ Supported (Q s r) (K.first s r)} := by
    have := isCompact_univ_pi fun s => isCompact_univ_pi fun r => compact_laws (K.first s r)
    convert this using 1
    ext Q
    simp [Set.mem_pi]
  have h₂ : IsCompact {Q : ∀ r t, B r t → Z r t → ℝ |
      ∀ r t, IsLaw (Q r t) ∧ Supported (Q r t) (K.second r t)} := by
    have := isCompact_univ_pi fun r => isCompact_univ_pi fun t => compact_laws (K.second r t)
    convert this using 1
    ext Q
    simp [Set.mem_pi]
  exact h₁.prod h₂

/-- A channel driven by an input law. -/
def drive {A B : Type} (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) : ℝ := p a * W a b

theorem drive_law {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {W : A → B → ℝ}
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) (hW : IsChannel W) :
    IsLaw (drive p W) ∧ Supported (drive p W) W := by
  refine ⟨⟨fun a b => mul_nonneg (hp a) (hW.nonneg a b), ?_⟩, fun a b h => ?_⟩
  · simp_rw [drive, ← mul_sum, hW.total, mul_one, ht]
  · rw [drive, h, mul_zero]

theorem some_law {A B : Type} [Fintype A] [Fintype B] [Nonempty A] {W : A → B → ℝ}
    (hW : IsChannel W) : ∃ Q : A → B → ℝ, IsLaw Q ∧ Supported Q W :=
  ⟨_, drive_law (p := fun _ => (Fintype.card A : ℝ)⁻¹) (fun _ => by positivity) (by simp) hW⟩

omit [Fintype S] [Fintype R] [Fintype T] in
theorem allowed_nonempty [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)] (hK : K.Valid) :
    (Allowed K).Nonempty := by
  choose Q hQ using fun s r => some_law (hK.first s r)
  choose Q' hQ' using fun r t => some_law (hK.second r t)
  exact ⟨(Q,Q'),hQ,hQ'⟩

omit [Fintype S] [Fintype R] [Fintype T] in
theorem budgets_nonneg {Q : LinkLaws A Y B Z} (h : Q ∈ Allowed K) :
    0 ≤ firstInfo Q ∧ 0 ≤ secondInfo Q :=
  ⟨fun s r => info_nonneg (h.1 s r).1, fun r t => info_nonneg (h.2 r t).1⟩

theorem divergence_nonneg (hK : K.Valid) {Q : LinkLaws A Y B Z} (h : Q ∈ Allowed K) :
    0 ≤ divergence K Q :=
  add_nonneg (sum_nonneg fun s _ => sum_nonneg fun r _ =>
      kl_nonneg (h.1 s r).1 (hK.first s r) (h.1 s r).2)
    (sum_nonneg fun r _ => sum_nonneg fun t _ =>
      kl_nonneg (h.2 r t).1 (hK.second r t) (h.2 r t).2)

theorem continuous_objective (K : Links A Y B Z) (hr : 0 ≤ r) :
    ContinuousOn (objective K r) (Allowed K) := by
  have h₁ : Continuous (divergence K) := by
    unfold divergence
    refine Continuous.add ?_ ?_
    · exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun r _ =>
        (continuous_kl (K.first s r)).comp (by fun_prop)
    · exact continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun t _ =>
        (continuous_kl (K.second r t)).comp (by fun_prop)
  have h₂ : Continuous (fun Q : LinkLaws A Y B Z => (firstInfo Q, secondInfo Q)) := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun s => continuous_pi fun r => continuous_info.comp (by fun_prop)
    · exact continuous_pi fun r => continuous_pi fun t => continuous_info.comp (by fun_prop)
  refine (h₁.add ((continuous_loss hr).comp h₂)).continuousOn.congr fun Q hQ => ?_
  obtain ⟨ha,hb⟩ := budgets_nonneg hQ
  simp only [objective, Pi.add_apply, Function.comp_apply, sup_eq_left.mpr ha, sup_eq_left.mpr hb]

/-- The minimum in (9) exists. -/
theorem exponent_attained [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (hK : K.Valid) (hr : 0 ≤ r) :
    ∃ Q ∈ Allowed K, objective K r Q = exponent K r ∧
      ∀ Q' ∈ Allowed K, exponent K r ≤ objective K r Q' := by
  have hc := (compact_allowed K).image_of_continuousOn (continuous_objective K hr)
  obtain ⟨Q,hQ,he⟩ := hc.sInf_mem ((allowed_nonempty hK).image _)
  exact ⟨Q,hQ,he,fun Q' h => csInf_le hc.bddBelow ⟨Q',h,rfl⟩⟩

variable [∀ s t, Nonempty (X s t)]

/-- Theorem 4. Joint success over noisy memoryless links decays at least at the
    minimum of total divergence plus routing loss. -/
theorem noisy_exponent [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    {n : ℕ} (hn : 0 < n) (hK : K.Valid) (hr : 0 ≤ r) (h : (n : ℝ) • r ≤ size X)
    (C : NoisyCode X (Letters n A) (Letters n Y) (Letters n B) (Letters n Z)) :
    noisySuccess (K.power n) C ≤ exp (-(n * exponent K r)) := by
  obtain ⟨_,_,_,hmin⟩ := exponent_attained hK hr
  by_cases hs : 0 < noisySuccess (K.power n) C
  · obtain ⟨Q,hQ,hb⟩ := conditioned_bound C hK hn hs hr h
    exact hb.trans (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (hmin Q hQ) (Nat.cast_nonneg n))))
  · exact (not_lt.mp hs).trans (exp_pos _).le

/-- Shannon capacity, the largest mutual information over input laws, in nats. -/
def capacity {A B : Type} [Fintype A] [Fintype B] (W : A → B → ℝ) : ℝ :=
  sSup {c | ∃ p : A → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ c = info (drive p W)}

theorem le_capacity {A B : Type} [Fintype A] [Fintype B] {W : A → B → ℝ} (hW : IsChannel W)
    {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) : info (drive p W) ≤ capacity W := by
  refine le_csSup ?_ ⟨p,hp,ht,rfl⟩
  obtain ⟨M,hM⟩ := (compact_laws W).bddAbove_image continuous_info.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨q,hq,hq',rfl⟩
  exact hM ⟨_, drive_law hq hq' hW, rfl⟩

theorem capacity_nonneg {A B : Type} [Fintype A] [Fintype B] {W : A → B → ℝ}
    (hW : IsChannel W) : 0 ≤ capacity W := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨q,hq,hq',rfl⟩
  exact info_nonneg (drive_law hq hq' hW).1

/-- Zero divergence bounds the mutual information by the capacity. -/
theorem info_le_capacity {A B : Type} [Fintype A] [Fintype B] {Q W : A → B → ℝ}
    (hW : IsChannel W) (h : IsLaw Q) (hs : Supported Q W) (hd : kl Q W = 0) :
    info Q ≤ capacity W := by
  have he : Q = drive (Channel.row Q) W := funext fun a => funext fun b => kl_zero h hW hs hd a b
  rw [he]
  exact le_capacity hW (row_nonneg h) h.total

def firstCapacity (K : Links A Y B Z) (s : S) (r : R) : ℝ := capacity (K.first s r)
def secondCapacity (K : Links A Y B Z) (r : R) (t : T) : ℝ := capacity (K.second r t)

theorem exponent_nonneg [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (hK : K.Valid) (hr : 0 ≤ r) : 0 ≤ exponent K r := by
  obtain ⟨Q,hQ,he,_⟩ := exponent_attained hK hr
  obtain ⟨ha,hb⟩ := budgets_nonneg hQ
  rw [← he]
  exact add_nonneg (divergence_nonneg hK hQ) (minimum_loss hr ha hb).1.1

/-- The exponent is positive outside the routing region at the capacities. -/
theorem exponent_pos [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (hK : K.Valid) (hr : 0 ≤ r)
    (no : ¬ Nonempty (Routing r (firstCapacity K) (secondCapacity K))) : 0 < exponent K r := by
  refine (exponent_nonneg hK hr).lt_of_ne' fun h0 => no ?_
  obtain ⟨Q,hQ,he,_⟩ := exponent_attained hK hr
  obtain ⟨ha,hb⟩ := budgets_nonneg hQ
  have hl := (minimum_loss hr ha hb).1.1
  have hd := divergence_nonneg hK hQ
  rw [h0, objective] at he
  obtain ⟨P⟩ := (loss_zero_iff hr ha hb).mp (by linarith)
  have hd0 : divergence K Q = 0 := by linarith
  have hp₁ (s : S) (r : R) : 0 ≤ kl (Q.1 s r) (K.first s r) :=
    kl_nonneg (hQ.1 s r).1 (hK.first s r) (hQ.1 s r).2
  have hp₂ (r : R) (t : T) : 0 ≤ kl (Q.2 r t) (K.second r t) :=
    kl_nonneg (hQ.2 r t).1 (hK.second r t) (hQ.2 r t).2
  have hz := (add_eq_zero_iff_of_nonneg
    (sum_nonneg fun s _ => sum_nonneg fun r _ => hp₁ s r)
    (sum_nonneg fun r _ => sum_nonneg fun t _ => hp₂ r t)).mp hd0
  have hz₁ (s : S) (r : R) : kl (Q.1 s r) (K.first s r) = 0 :=
    (sum_eq_zero_iff_of_nonneg fun r _ => hp₁ s r).mp
      ((sum_eq_zero_iff_of_nonneg fun s _ => sum_nonneg fun r _ => hp₁ s r).mp hz.1 s
        (mem_univ s)) r (mem_univ r)
  have hz₂ (r : R) (t : T) : kl (Q.2 r t) (K.second r t) = 0 :=
    (sum_eq_zero_iff_of_nonneg fun t _ => hp₂ r t).mp
      ((sum_eq_zero_iff_of_nonneg fun r _ => sum_nonneg fun t _ => hp₂ r t).mp hz.2 r
        (mem_univ r)) t (mem_univ t)
  exact ⟨{ P with
    first := fun s r => (P.first s r).trans
      (info_le_capacity (hK.first s r) (hQ.1 s r).1 (hQ.1 s r).2 (hz₁ s r))
    second := fun r t => (P.second r t).trans
      (info_le_capacity (hK.second r t) (hQ.2 r t).1 (hQ.2 r t).2 (hz₂ r t)) }⟩

omit [∀ s t, Fintype (X s t)] [∀ s t, Nonempty (X s t)] in
/-- Rates outside the routing region at the Shannon capacities force exponentially
    small joint success, uniformly over block lengths, message sets and codes. -/
theorem noisy_strong_converse [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (hK : K.Valid) (hr : 0 ≤ r)
    (no : ¬ Nonempty (Routing r (firstCapacity K) (secondCapacity K))) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ (X : S → T → Type) [∀ s t, Fintype (X s t)]
      [∀ s t, Nonempty (X s t)]
      (C : NoisyCode X (Letters n A) (Letters n Y) (Letters n B) (Letters n Z)),
      (n : ℝ) • r ≤ size X → noisySuccess (K.power n) C ≤ exp (-(c * n)) :=
  ⟨exponent K r, exponent_pos hK hr no, fun n hn X _ _ C h =>
    (noisy_exponent hn hK hr h C).trans (le_of_eq (by rw [mul_comm]))⟩

end TwoStage

#print axioms TwoStage.compact_allowed
#print axioms TwoStage.allowed_nonempty
#print axioms TwoStage.divergence_nonneg
#print axioms TwoStage.continuous_objective
#print axioms TwoStage.exponent_attained
#print axioms TwoStage.noisy_exponent
#print axioms TwoStage.le_capacity
#print axioms TwoStage.capacity_nonneg
#print axioms TwoStage.info_le_capacity
#print axioms TwoStage.exponent_nonneg
#print axioms TwoStage.exponent_pos
#print axioms TwoStage.noisy_strong_converse
