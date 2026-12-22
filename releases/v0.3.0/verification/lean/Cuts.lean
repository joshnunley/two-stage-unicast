import Endpoint

/-! The example of Section 2. Every directed cut inequality holds and no routing exists. -/

noncomputable section
open scoped Classical
open Finset Real
namespace TwoStage.Cuts

/-- Sources A and C are 0 and 1, sinks a and b are 0 and 1, and relays 1, 2, 3 are 0, 1, 2. -/
def demand : Fin 2 → Fin 2 → ℕ := ![![1,1],![1,0]]
def first : Fin 2 → Fin 3 → ℕ := ![![1,1,0],![0,1,1]]
def second : Fin 3 → Fin 2 → ℕ := ![![1,1],![1,0],![0,1]]

/-- For every set of vertices, given by its sources, relays and sinks, the demand that has
    to leave the set is at most the capacity of the links leaving it. -/
theorem every_cut : ∀ (P : Finset (Fin 2)) (M : Finset (Fin 3)) (Q : Finset (Fin 2)),
    ∑ s ∈ P, ∑ t ∈ Qᶜ, demand s t ≤
      (∑ s ∈ P, ∑ r ∈ Mᶜ, first s r) + ∑ r ∈ M, ∑ t ∈ Qᶜ, second r t := by decide

def rate (z : ℕ) : ℝ := z

theorem no_routing : ¬ Nonempty (Routing (fun s t => rate (demand s t))
    (fun s r => rate (first s r)) fun r t => rate (second r t)) := by
  rintro ⟨P⟩
  let p : Fin 2 → Fin 3 → ℕ := ![![1,0,1],![1,0,0]]
  let q : Fin 3 → Fin 2 → ℕ := ![![0,0],![1,1],![1,0]]
  have hp : ∀ s r t, demand s t ≤ p s r + q r t := by decide
  have h := P.test (fun s t => rate (demand s t)) (fun s r => rate (p s r))
    (fun r t => rate (q r t)) (fun s t => Nat.cast_nonneg _) (fun s r => Nat.cast_nonneg _)
    (fun r t => Nat.cast_nonneg _) (fun s r t => by unfold rate; exact_mod_cast hp s r t)
  norm_num [cost, rate, demand, first, second, p, q, Fin.sum_univ_succ] at h

/-- No choice of alphabets gives an exact code within these budgets, for messages
    of at least the demanded sizes and any positive number of nats per unit. -/
theorem no_code {X : Fin 2 → Fin 2 → Type} {A : Fin 2 → Fin 3 → Type} {B : Fin 3 → Fin 2 → Type}
    [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
    [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (C : Code X A B) {c : ℝ} (hc : 0 < c) (hx : (c • fun s t => rate (demand s t)) ≤ size X)
    (ha : size A ≤ c • fun s r => rate (first s r))
    (hb : size B ≤ c • fun r t => rate (second r t)) : False := by
  obtain ⟨P⟩ := two_stage_routing C
  exact no_routing (reduce hc (fun s t => Nat.cast_nonneg _) hx ha hb P)

/-! The example of Section 13. Two sources have one unit arc each into one relay, and the relay
    has an arc of capacity two to each of two sinks. Arc 0 and arc 1 leave the sources.
    Arc 2 and arc 3 enter the sinks. -/

def capacities : Fin 4 → ℕ := ![1,1,2,2]
def sourceArc : Fin 2 → Fin 4 := ![0,1]
def sinkArc : Fin 2 → Fin 4 := ![2,3]

/-- The arcs in F separate source i from sink j. -/
def Separates (F : Finset (Fin 4)) (i j : Fin 2) : Prop := sourceArc i ∈ F ∨ sinkArc j ∈ F

instance (F : Finset (Fin 4)) (i j : Fin 2) : Decidable (Separates F i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The source arc is the only minimum cut of each pair. It does not separate the other
    source from this sink. -/
theorem source_cuts : ∀ i : Fin 2,
    (Separates {sourceArc i} i i ∧ ∀ F, Separates F i i → F ≠ {sourceArc i} →
      ∑ e ∈ ({sourceArc i} : Finset (Fin 4)), capacities e < ∑ e ∈ F, capacities e) ∧
    ∀ j, j ≠ i → ¬ Separates {sourceArc i} j i := by decide

end TwoStage.Cuts

#print axioms TwoStage.Cuts.every_cut
#print axioms TwoStage.Cuts.no_routing
#print axioms TwoStage.Cuts.no_code
#print axioms TwoStage.Cuts.source_cuts
