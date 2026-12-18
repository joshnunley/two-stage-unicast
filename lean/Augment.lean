import Balance
import Duality

/-! The deficit can be paid at a single additional relay with a separate
    budget at each sender and each receiver. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]

variable {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}

def incoming (a : S → R → ℝ) (g : ℝ) (s : S) (r : Option R) : ℝ :=
  r.elim g (a s)

def outgoing (b : R → T → ℝ) (g : ℝ) (r : Option R) (t : T) : ℝ :=
  r.elim g (fun z => b z t)

theorem extra_relay {g : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (h : ∀ {d p q} {u : S → ℕ} {v : T → ℕ}, Prices d p q → (∀ s t, d s t ≤ u s + v t) →
      natCost d x ≤ natCost p a + natCost q b + ((∑ s, (u s : ℝ)) + ∑ t, (v t : ℝ)) * g) :
    Nonempty (Routing x (incoming a g) (outgoing b g)) := by
  have hi : 0 ≤ incoming a g := by
    intro s r
    cases r with
    | none => exact hg
    | some r => exact ha s r
  have ho : 0 ≤ outgoing b g := by
    intro r t
    cases r with
    | none => exact hg
    | some r => exact hb r t
  apply route hx
  apply integral_to_real hx hi ho
  intro d p q h'
  refine (h (d := d) (p := fun s r => p s (some r)) (q := fun r => q (some r))
    (u := fun s => p s none) (v := q none) (fun s r t => h' s (some r) t)
    (fun s t => h' s none t)).trans ?_
  simp only [natCost,cost,Fintype.sum_option,incoming,outgoing,Option.elim_none,Option.elim_some,
    sum_add_distrib, ← sum_mul]
  exact le_of_eq (by ring)

structure PartialRouting (x : S → T → ℝ) (a : S → R → ℝ) (b : R → T → ℝ) (g : ℝ) where
  lost : S → T → ℝ
  pos : ∀ s t, 0 ≤ lost s t
  bounded : ∀ s t, lost s t ≤ x s t
  sender : ∀ s, (∑ t, lost s t) ≤ g
  receiver : ∀ t, (∑ s, lost s t) ≤ g
  plan : Routing (x - lost) a b

def discard {g : ℝ} (P : Routing x (incoming a g) (outgoing b g)) :
    PartialRouting x a b g where
  lost s t := P.flow s t none
  pos s t := P.nonnegative s t none
  bounded s t := (single_le_sum (s := univ) (f := P.flow s t)
    (fun r _ => P.nonnegative s t r) (mem_univ none)).trans (P.demand s t).le
  sender s := P.first s none
  receiver t := P.second none t
  plan := {
    flow := fun s t r => P.flow s t (some r)
    nonnegative := fun s t r => P.nonnegative s t (some r)
    demand := by
      intro s t
      have hh := P.demand s t
      rw [Fintype.sum_option] at hh
      change _ = x s t - P.flow s t none
      exact eq_sub_of_add_eq' hh
    first := fun s r => P.first s (some r)
    second := fun r t => P.second (some r) t }

end TwoStage

namespace Information
variable {Ω : Type}
variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]
namespace Diagram
variable (W : Diagram Ω S R T)
variable {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}
variable {u : S → ℕ} {v : T → ℕ}
variable [Fintype Ω] [Nonempty Ω]
variable {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}
variable {m : S → R → ℝ} {n : R → T → ℝ}
open TwoStage

theorem partial_routing (hx : ∀ s t, H (W.cell s t) ≤ x s t)
    (ha : W.First m a) (hb : W.Second n b) :
    Nonempty (PartialRouting x a b (W.gap x m n)) := by
  obtain ⟨P⟩ := extra_relay (x := x) (a := a) (b := b)
    (fun s t => (nonnegative _).trans (hx s t)) ha.positive hb.positive (W.gap_pos hx ha hb)
    (fun h h' => W.inequality hx ha hb h h')
  exact ⟨discard P⟩

end Diagram
end Information

#print axioms TwoStage.extra_relay
#print axioms TwoStage.discard
#print axioms Information.Diagram.partial_routing
