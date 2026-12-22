import Sharp
import Converse

/-! The minimum endpoint loss. Closedness follows from the price tests,
including at zero capacities. -/
noncomputable section
open scoped Classical
open Finset Real
namespace TwoStage
variable {S R T : Type} [Fintype S] [Fintype R] [Fintype T]
variable {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ} {g : ℝ}

theorem Routing.test (P : Routing x a b) : Test x a b := by
  intro d p q _ hp hq h
  calc
    cost d x ≤ ∑ s, ∑ t, ∑ r, (p s r * P.flow s t r + q r t * P.flow s t r) := by
      apply sum_le_sum
      intro s _
      apply sum_le_sum
      intro t _
      rw [← P.demand s t, mul_sum]
      refine sum_le_sum fun r _ => ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (h s r t) (P.nonnegative s t r)
    _ ≤ cost p a + cost q b := by
      simp only [sum_add_distrib]
      apply add_le_add
      · refine sum_le_sum fun s _ => ?_
        rw [sum_comm]
        refine sum_le_sum fun r _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (P.first s r) (hp s r)
      · rw [sum_comm]
        unfold cost
        rw [sum_comm (f := fun r t => q r t * b r t)]
        refine sum_le_sum fun t _ => ?_
        rw [sum_comm]
        refine sum_le_sum fun r _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (P.second r t) (hq r t)

def PartialRouting.lift (P : PartialRouting x a b g) :
    Routing x (incoming a g) (outgoing b g) where
  flow s t r := r.elim (P.lost s t) (P.plan.flow s t)
  nonnegative s t r := by cases r; exact P.pos s t; exact P.plan.nonnegative s t _
  demand s t := by
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, P.plan.demand,
      Pi.sub_apply, add_sub_cancel]
  first s r := by cases r; exact P.sender s; exact P.plan.first s _
  second r t := by cases r; exact P.receiver t; exact P.plan.second _ t

def Feasible (x : S → T → ℝ) (a : S → R → ℝ) (b : R → T → ℝ) : Set ℝ :=
  {g | 0 ≤ g ∧ Nonempty (PartialRouting x a b g)}

def loss (x : S → T → ℝ) (a : S → R → ℝ) (b : R → T → ℝ) :=
  sInf (Feasible x a b)

theorem loss_le (hg : 0 ≤ g) (P : Nonempty (PartialRouting x a b g)) :
    loss x a b ≤ g :=
  csInf_le (show BddBelow (Feasible x a b) from ⟨0, fun _ h => h.1⟩) ⟨hg,P⟩

theorem feasible_closed (hx : 0 ≤ x) : IsClosed (Feasible x a b) := by
  let E : Set ℝ := Set.Ici 0 ∩
    ⋂ (d : S → T → ℝ) (p : S → Option R → ℝ) (q : Option R → T → ℝ)
      (_ : 0 ≤ d) (_ : 0 ≤ p) (_ : 0 ≤ q) (_ : ∀ s r t, d s t ≤ p s r + q r t),
      {z | cost d x ≤ cost p (incoming a z) + cost q (outgoing b z)}
  have he : Feasible x a b = E := by
    ext z
    simp only [E, Feasible, Set.mem_inter_iff, Set.mem_Ici, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨hz, ⟨P⟩⟩
      exact ⟨hz,P.lift.test⟩
    · rintro ⟨hz,hh⟩
      obtain ⟨P⟩ := route hx (show Test x (incoming a z) (outgoing b z) from hh)
      exact ⟨hz,⟨discard P⟩⟩
  rw [he]
  apply isClosed_Ici.inter
  refine isClosed_iInter fun d => isClosed_iInter fun p => isClosed_iInter fun q =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const ?_
  unfold cost
  apply Continuous.add
  · apply continuous_finsetSum
    intro s _
    apply continuous_finsetSum
    intro r _
    cases r <;> simp only [incoming,Option.elim_none,Option.elim_some] <;> fun_prop
  · apply continuous_finsetSum
    intro r _
    apply continuous_finsetSum
    intro t _
    cases r <;> simp only [outgoing,Option.elim_none,Option.elim_some] <;> fun_prop

theorem minimum_loss (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLeast (Feasible x a b) (loss x a b) := by
  let g := ∑ s, ∑ t, x s t
  have h : ∀ s t, 0 ≤ x s t := hx
  have hg : 0 ≤ g := sum_nonneg fun s _ => sum_nonneg fun t _ => h s t
  have P : PartialRouting x a b g := {
    lost := x
    pos := h
    bounded := fun _ _ => le_rfl
    sender := fun s => single_le_sum (f := fun i => ∑ t, x i t)
      (fun i _ => sum_nonneg fun j _ => h i j) (mem_univ s)
    receiver := by
      intro t
      unfold g
      rw [sum_comm]
      exact single_le_sum (f := fun j => ∑ i, x i j)
        (fun j _ => sum_nonneg fun i _ => h i j) (mem_univ t)
    plan := {
      flow := 0
      nonnegative := fun _ _ _ => le_rfl
      demand := by simp
      first := by intro s r; simpa using (show 0 ≤ a s r from ha s r)
      second := by intro r t; simpa using (show 0 ≤ b r t from hb r t) } }
  exact ⟨(feasible_closed hx).csInf_mem ⟨g,hg,⟨P⟩⟩ ⟨0,fun _ hz => hz.1⟩,
    fun _ hz => loss_le hz.1 hz.2⟩

theorem loss_zero_iff (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    loss x a b = 0 ↔ Nonempty (Routing x a b) := by
  have hm := minimum_loss hx ha hb
  constructor
  · intro hz
    obtain ⟨P⟩ := hm.1.2
    have he : P.lost = 0 := by
      funext s t
      exact le_antisymm ((single_le_sum (f := P.lost s) (fun i _ => P.pos s i)
        (mem_univ t)).trans ((P.sender s).trans hz.le)) (P.pos s t)
    have hp := P.plan
    rw [he,sub_zero] at hp
    exact ⟨hp⟩
  · rintro ⟨P⟩
    refine le_antisymm (loss_le le_rfl ⟨⟨0,fun _ _ => le_rfl,hx,?_,?_,?_⟩⟩) hm.1.1
    · simp
    · simp
    · simpa using P

end TwoStage
#print axioms TwoStage.Routing.test
#print axioms TwoStage.PartialRouting.lift
#print axioms TwoStage.loss_le
#print axioms TwoStage.feasible_closed
#print axioms TwoStage.minimum_loss
#print axioms TwoStage.loss_zero_iff
