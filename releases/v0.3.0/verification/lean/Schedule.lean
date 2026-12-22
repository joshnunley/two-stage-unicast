import Endpoint

/-! Two synchronous rounds of transmissions on one graph. Vertices keep everything they
    know. An exact schedule gives a fractional routing along at most two transmissions,
    and shared budgets on undirected edges are respected. -/

noncomputable section
open scoped Classical
open Finset Real
namespace TwoStage

section bundles
variable {S R T E F : Type} [Fintype S] [Fintype R] [Fintype T] [Fintype E] [Fintype F]
variable {x : S → T → ℝ}

/-- The share of a transmission in its bundle of parallel transmissions. -/
def share {I J E : Type} [Fintype E] (ends : E → I × J) (c : E → ℝ) (i : I) (j : J) (e : E) : ℝ :=
  if ends e = (i,j) then c e / ∑ f with ends f = (i,j), c f else 0

theorem share_nonneg {I J : Type} {ends : E → I × J} {c : E → ℝ} (hc : 0 ≤ c) (i : I) (j : J)
    (e : E) : 0 ≤ share ends c i j e := by
  unfold share
  split
  · exact div_nonneg (hc e) (sum_nonneg fun f _ => hc f)
  · exact le_rfl

theorem share_load {I J : Type} {ends : E → I × J} {c : E → ℝ} (hc : 0 ≤ c) (i : I) (j : J)
    (e : E) {z : ℝ} (hz : z ≤ ∑ f with ends f = (i,j), c f) (hz' : 0 ≤ z) :
    z * share ends c i j e ≤ if ends e = (i,j) then c e else 0 := by
  unfold share
  split
  · rcases (hz'.trans hz).eq_or_lt with h | h
    · rw [← h, div_zero, mul_zero]; exact hc e
    · rw [mul_div_assoc', div_le_iff₀ h, mul_comm]
      exact mul_le_mul_of_nonneg_left hz (hc e)
  · rw [mul_zero]

theorem share_total {I J : Type} {ends : E → I × J} {c : E → ℝ} (i : I) (j : J)
    {z : ℝ} (hz : z ≤ ∑ f with ends f = (i,j), c f) (hz' : 0 ≤ z) :
    z * ∑ e, share ends c i j e = z := by
  unfold share
  rw [← sum_filter, ← sum_div]
  rcases (hz'.trans hz).eq_or_lt with h | h
  · rw [le_antisymm (hz.trans h.ge) hz', zero_mul]
  · rw [div_self h.ne', mul_one]

theorem share_le_one {I J : Type} {ends : E → I × J} {c : E → ℝ} (i : I) (j : J) :
    ∑ e, share ends c i j e ≤ 1 := by
  unfold share
  rw [← sum_filter, ← sum_div]
  exact div_self_le_one _

/-- Split a routing through bundles over their individual transmissions. -/
theorem split_bundles {ends : E → S × R} {ends' : F → R × T} {c : E → ℝ} {c' : F → ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (P : Routing x (fun s r => ∑ e with ends e = (s,r), c e)
      fun r t => ∑ f with ends' f = (r,t), c' f) :
    ∃ g : S → T → E → F → ℝ, (∀ s t e f, 0 ≤ g s t e f) ∧
      (∀ s t e f, g s t e f ≠ 0 → ∃ r, ends e = (s,r) ∧ ends' f = (r,t)) ∧
      (∀ s t, ∑ e, ∑ f, g s t e f = x s t) ∧
      (∀ e, ∑ s, ∑ t, ∑ f, g s t e f ≤ c e) ∧ ∀ f, ∑ s, ∑ t, ∑ e, g s t e f ≤ c' f := by
  have hf (s : S) (t : T) (r : R) : P.flow s t r ≤ ∑ e with ends e = (s,r), c e :=
    (single_le_sum (f := fun t => P.flow s t r) (fun t _ => P.nonnegative s t r)
      (mem_univ t)).trans (P.first s r)
  have hf' (s : S) (t : T) (r : R) : P.flow s t r ≤ ∑ f with ends' f = (r,t), c' f :=
    (single_le_sum (f := fun s => P.flow s t r) (fun s _ => P.nonnegative s t r)
      (mem_univ s)).trans (P.second r t)
  have hg (s : S) (t : T) (e : E) (f : F) (r : R) :
      0 ≤ P.flow s t r * share ends c s r e * share ends' c' r t f :=
    mul_nonneg (mul_nonneg (P.nonnegative s t r) (share_nonneg hc s r e)) (share_nonneg hc' r t f)
  refine ⟨fun s t e f => ∑ r, P.flow s t r * share ends c s r e * share ends' c' r t f,
    fun s t e f => sum_nonneg fun r _ => hg s t e f r, fun s t e f h => ?_, fun s t => ?_,
    fun e => ?_, fun f => ?_⟩
  · obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero h
    refine ⟨r, ?_, ?_⟩
    · by_contra he
      exact hr (by rw [share, if_neg he, mul_zero, zero_mul])
    · by_contra he
      exact hr (by rw [share.eq_1 ends', if_neg he, mul_zero])
  · calc
      _ = ∑ r, (P.flow s t r * ∑ e, share ends c s r e) * ∑ f, share ends' c' r t f := by
        rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum univ (share ends c s r), sum_mul]
        exact sum_congr rfl fun e _ => (mul_sum _ _ _).symm
      _ = ∑ r, P.flow s t r := by
        refine sum_congr rfl fun r _ => ?_
        rw [share_total s r (hf s t r) (P.nonnegative s t r),
          share_total r t (hf' s t r) (P.nonnegative s t r)]
      _ = x s t := P.demand s t
  · calc
      _ ≤ ∑ s, ∑ t, ∑ r, P.flow s t r * share ends c s r e := by
        refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
        rw [sum_comm]
        refine sum_le_sum fun r _ => ?_
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (share_le_one r t) (mul_nonneg (P.nonnegative s t r)
          (share_nonneg hc s r e))).trans (mul_one _).le
      _ = ∑ s, ∑ r, (∑ t, P.flow s t r) * share ends c s r e := by
        refine sum_congr rfl fun s _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun r _ => (sum_mul _ _ _).symm
      _ ≤ ∑ s, ∑ r, if ends e = (s,r) then c e else 0 :=
        sum_le_sum fun s _ => sum_le_sum fun r _ => share_load hc s r e (P.first s r)
          (sum_nonneg fun t _ => P.nonnegative s t r)
      _ = c e := by
        rw [← Fintype.sum_prod_type (fun p : S × R => if ends e = (p.1,p.2) then c e else 0)]
        simp
  · calc
      _ ≤ ∑ s, ∑ t, ∑ r, P.flow s t r * share ends' c' r t f := by
        refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
        rw [sum_comm]
        refine sum_le_sum fun r _ => ?_
        have : ∑ e, P.flow s t r * share ends c s r e * share ends' c' r t f =
            (P.flow s t r * share ends' c' r t f) * ∑ e, share ends c s r e := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by ring
        rw [this]
        exact (mul_le_mul_of_nonneg_left (share_le_one s r) (mul_nonneg (P.nonnegative s t r)
          (share_nonneg hc' r t f))).trans (mul_one _).le
      _ = ∑ r, ∑ t, (∑ s, P.flow s t r) * share ends' c' r t f := by
        rw [sum_comm, sum_congr rfl fun t _ => sum_comm, sum_comm]
        exact sum_congr rfl fun r _ => sum_congr rfl fun t _ => (sum_mul _ _ _).symm
      _ ≤ ∑ r, ∑ t, if ends' f = (r,t) then c' f else 0 :=
        sum_le_sum fun r _ => sum_le_sum fun t _ => share_load hc' r t f (P.second r t)
          (sum_nonneg fun s _ => P.nonnegative s t r)
      _ = c' f := by
        rw [← Fintype.sum_prod_type (fun p : R × T => if ends' f = (p.1,p.2) then c' f else 0)]
        simp

end bundles

/-- The transmissions of two rounds. Each has a sender, a recipient and an alphabet. -/
structure Rounds (V E F : Type) where
  ends : E → V × V
  ends' : F → V × V
  alph : E → Type
  alph' : F → Type

variable {V E F : Type} (G : Rounds V E F) (X : V → V → Type)

/-- What a vertex knows at the start, namely its messages for all vertices. -/
abbrev Start (v : V) := ∀ u, X v u
/-- What a vertex knows after the first round. -/
abbrev Middle (v : V) := Start X v × ∀ e : {e // (G.ends e).2 = v}, G.alph e
/-- What a vertex knows after both rounds. -/
abbrev Final (v : V) := Middle G X v × ∀ f : {f // (G.ends' f).2 = v}, G.alph' f

/-- Local operations of a schedule. -/
structure Schedule where
  send : ∀ e, Start X (G.ends e).1 → G.alph e
  send' : ∀ f, Middle G X (G.ends' f).1 → G.alph' f
  read : ∀ v, Final G X v → ∀ u, X u v

namespace Schedule
variable {G X} (C : Schedule G X)

def middle (w : ∀ u v, X u v) (v : V) : Middle G X v := (w v, fun e => C.send e (w _))
def final (w : ∀ u v, X u v) (v : V) : Final G X v :=
  (C.middle w v, fun f => C.send' f (C.middle w _))

/-- Every vertex recovers all messages addressed to it. -/
def Exact : Prop := ∀ w v u, C.read v (C.final w v) u = w u v

/-- Waiting at a vertex is a step that carries everything the vertex knows. -/
def stepEnds (ends : E → V × V) : E ⊕ V → V × V := Sum.elim ends fun v => (v,v)

abbrev FirstStep (G : Rounds V E F) (X : V → V → Type) : E ⊕ V → Type :=
  Sum.elim G.alph (Start X)
abbrev SecondStep (G : Rounds V E F) (X : V → V → Type) : F ⊕ V → Type :=
  Sum.elim G.alph' (Middle G X)

abbrev FirstBundle (G : Rounds V E F) (X : V → V → Type) (s r : V) :=
  ∀ e : {e // stepEnds G.ends e = (s,r)}, FirstStep G X e
abbrev SecondBundle (G : Rounds V E F) (X : V → V → Type) (r t : V) :=
  ∀ f : {f // stepEnds G.ends' f = (r,t)}, SecondStep G X f

/-- Read a table at an equal vertex. -/
def carry {P : V → Type} {u v : V} (h : u = v) (x : P v) : P u := h ▸ x

/-- Contents of a first step, computed from what its sender knows. -/
def sendStep (s r : V) (x : Start X s) : FirstBundle G X s r
  | ⟨.inl e,h⟩ => C.send e (carry (P := Start X) (congrArg Prod.fst h) x)
  | ⟨.inr v,h⟩ => carry (P := Start X) (u := v) (congrArg Prod.fst h) x

/-- What a vertex knows after the first round, from the steps that end at it. -/
def gather (r : V) (y : ∀ s, FirstBundle G X s r) : Middle G X r :=
  (y r ⟨.inr r,rfl⟩, fun e => y (G.ends e).1 ⟨.inl e.1,Prod.ext rfl e.2⟩)

def relayStep (r t : V) (m : Middle G X r) : SecondBundle G X r t
  | ⟨.inl f,h⟩ => C.send' f (carry (P := Middle G X) (congrArg Prod.fst h) m)
  | ⟨.inr v,h⟩ => carry (P := Middle G X) (u := v) (congrArg Prod.fst h) m

def gather' (t : V) (z : ∀ r, SecondBundle G X r t) : Final G X t :=
  (z t ⟨.inr t,rfl⟩, fun f => z (G.ends' f).1 ⟨.inl f.1,Prod.ext rfl f.2⟩)

theorem gather_send (w : ∀ u v, X u v) (r : V) :
    gather r (fun s => C.sendStep s r (w s)) = C.middle w r := rfl

theorem gather_relay (w : ∀ u v, X u v) (t : V) :
    gather' t (fun r => C.relayStep r t (C.middle w r)) = C.final w t := rfl

/-- The code for three copies of the vertex set. -/
def layered (h : C.Exact) : Code X (FirstBundle G X) (SecondBundle G X) where
  send s r x := C.sendStep s r x
  relay r t y := C.relayStep r t (gather r y)
  read t z := C.read t (gather' t z)
  correct w t := by
    funext s
    simp only [gather_send, gather_relay]
    exact h w t s

variable [Fintype V] [Fintype E] [Fintype F]
variable [∀ e, Fintype (G.alph e)] [∀ f, Fintype (G.alph' f)] [∀ u v, Fintype (X u v)]

instance (e : E ⊕ V) : Fintype (FirstStep G X e) :=
  match e with
  | .inl e => inferInstanceAs (Fintype (G.alph e))
  | .inr v => inferInstanceAs (Fintype (Start X v))

instance (f : F ⊕ V) : Fintype (SecondStep G X f) :=
  match f with
  | .inl f => inferInstanceAs (Fintype (G.alph' f))
  | .inr v => inferInstanceAs (Fintype (Middle G X v))

omit [Fintype V] in
theorem bundle_size {L : Type} [Fintype L] [DecidableEq L] {ends : L → V × V} {D : L → Type}
    [∀ e, Fintype (D e)] [∀ e, Nonempty (D e)] :
    size (fun s r => ∀ e : {e // ends e = (s,r)}, D e) =
      fun s r => ∑ e with ends e = (s,r), log (Fintype.card (D e)) := by
  funext s r
  unfold size
  rw [Fintype.card_pi]
  push_cast
  rw [log_prod fun e _ => by exact_mod_cast Fintype.card_ne_zero]
  exact (sum_subtype _ (by simp) fun e => log (Fintype.card (D e))).symm

variable [∀ e, Nonempty (G.alph e)] [∀ f, Nonempty (G.alph' f)] [∀ u v, Nonempty (X u v)]

instance (e : E ⊕ V) : Nonempty (FirstStep G X e) :=
  match e with
  | .inl e => inferInstanceAs (Nonempty (G.alph e))
  | .inr v => inferInstanceAs (Nonempty (Start X v))

instance (f : F ⊕ V) : Nonempty (SecondStep G X f) :=
  match f with
  | .inl f => inferInstanceAs (Nonempty (G.alph' f))
  | .inr v => inferInstanceAs (Nonempty (Middle G X v))

/-- An exact schedule of two rounds gives a fractional routing. A unit of demand from s to t
    takes a transmission or waits in each round. Every transmission carries at most the
    log size of its alphabet. -/
theorem schedule_routing [Nonempty V] (h : C.Exact) :
    ∃ g : V → V → E ⊕ V → F ⊕ V → ℝ, (∀ s t e f, 0 ≤ g s t e f) ∧
      (∀ s t e f, g s t e f ≠ 0 →
        ∃ r, stepEnds G.ends e = (s,r) ∧ stepEnds G.ends' f = (r,t)) ∧
      (∀ s t, ∑ e, ∑ f, g s t e f = size X s t) ∧
      (∀ e : E, ∑ s, ∑ t, ∑ f, g s t (.inl e) f ≤ log (Fintype.card (G.alph e))) ∧
      ∀ f : F, ∑ s, ∑ t, ∑ e, g s t e (.inl f) ≤ log (Fintype.card (G.alph' f)) := by
  obtain ⟨P⟩ := two_stage_routing (C.layered h)
  have e₁ : size (FirstBundle G X) = _ :=
    bundle_size (ends := stepEnds G.ends) (D := FirstStep G X)
  have e₂ : size (SecondBundle G X) = _ :=
    bundle_size (ends := stepEnds G.ends') (D := SecondStep G X)
  rw [e₁, e₂] at P
  obtain ⟨g,h₁,h₂,h₃,h₄,h₅⟩ := split_bundles (fun _ => log_natCast_nonneg _)
    (fun _ => log_natCast_nonneg _) P
  exact ⟨g,h₁,h₂,h₃,fun e => h₄ (.inl e),fun f => h₅ (.inl f)⟩

/-- On an undirected graph every transmission uses one edge, in either direction. If all
    transmissions in both rounds fit the shared capacities, so does the routing. -/
theorem undirected_routing [Nonempty V] (h : C.Exact) {U : Type} [Fintype U]
    (edge : E → U) (edge' : F → U) (cap : U → ℝ)
    (hcap : ∀ u, (∑ e with edge e = u, log (Fintype.card (G.alph e))) +
      ∑ f with edge' f = u, log (Fintype.card (G.alph' f)) ≤ cap u) :
    ∃ g : V → V → E ⊕ V → F ⊕ V → ℝ, (∀ s t e f, 0 ≤ g s t e f) ∧
      (∀ s t e f, g s t e f ≠ 0 →
        ∃ r, stepEnds G.ends e = (s,r) ∧ stepEnds G.ends' f = (r,t)) ∧
      (∀ s t, ∑ e, ∑ f, g s t e f = size X s t) ∧
      ∀ u, (∑ e with edge e = u, ∑ s, ∑ t, ∑ f, g s t (.inl e) f) +
        ∑ f with edge' f = u, ∑ s, ∑ t, ∑ e, g s t e (.inl f) ≤ cap u := by
  obtain ⟨g,h₁,h₂,h₃,h₄,h₅⟩ := C.schedule_routing h
  exact ⟨g,h₁,h₂,h₃,fun u => (add_le_add (sum_le_sum fun e _ => h₄ e)
    (sum_le_sum fun f _ => h₅ f)).trans (hcap u)⟩

end Schedule
end TwoStage

#print axioms TwoStage.split_bundles
#print axioms TwoStage.Schedule.gather_send
#print axioms TwoStage.Schedule.gather_relay
#print axioms TwoStage.Schedule.layered
#print axioms TwoStage.Schedule.bundle_size
#print axioms TwoStage.Schedule.schedule_routing
#print axioms TwoStage.Schedule.undirected_routing
