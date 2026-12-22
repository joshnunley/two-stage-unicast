import Independence
import Scaling
import Duality

/-! Routing the information that the sinks obtain. The rows of different sources are
    independent. Messages at the same source may be dependent, and no decoding is assumed. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
open TwoStage

/-- Messages and link outputs, as partitions of the sample space. -/
structure Experiment (Ω S R T : Type) where
  cell : S → T → Setoid Ω
  first : S → R → Setoid Ω
  second : R → T → Setoid Ω

namespace Experiment
variable {Ω S R T : Type} [Fintype S] [Fintype R] [Fintype T]
variable (W : Experiment Ω S R T)

def input (s : S) : Setoid Ω := joint (W.cell s)
def row (s : S) : Setoid Ω := joint (W.first s) ⊓ W.input s
def received (r : R) : Setoid Ω := joint fun s => W.first s r
def output (t : T) : Setoid Ω := joint fun r => W.second r t

variable (ρ : S × T → ℕ)

/-- All messages before a given one in the chosen order. -/
def earlier (c : S × T) : Setoid Ω := before univ ρ (fun c => W.cell c.1 c.2) c

/-- The earlier messages at the same source. -/
def beside (s : S) (t : T) : Setoid Ω := before univ (fun t => ρ (s,t)) (W.cell s) t

def known (p : S → R → ℕ) (s : S) (i : ℕ) : Setoid Ω := mask (W.first s) (p s) i

/-- What a read at sink t and level j uses from source s. -/
def view (d : S → T → ℕ) (p : S → R → ℕ) (t : T) (j : ℕ) (s : S) : Setoid Ω :=
  if j < d s t then W.beside ρ s t ⊓ W.known p s (d s t - 1 - j) else W.row s

omit [Fintype S] in
theorem row_cell (s : S) (t : T) : W.row s ≤ W.cell s t := inf_le_right.trans (joint_le _ t)
omit [Fintype S] in
theorem row_first (s : S) (r : R) : W.row s ≤ W.first s r := inf_le_left.trans (joint_le _ r)

omit [Fintype S] in
theorem row_beside (s : S) (t : T) : W.row s ≤ W.beside ρ s t :=
  Finset.le_inf fun t' _ => W.row_cell s t'

omit [Fintype S] in
theorem row_view (d : S → T → ℕ) (p : S → R → ℕ) (t : T) (j : ℕ) (s : S) :
    W.row s ≤ W.view ρ d p t j s := by
  unfold view
  split
  · exact le_inf (W.row_beside ρ s t) (le_mask fun r _ => W.row_first s r)
  · exact le_rfl

omit [Fintype R] in
theorem earlier_beside (s : S) (t : T) : W.earlier ρ (s,t) ≤ W.beside ρ s t := by
  refine Finset.le_inf fun t' h => ?_
  exact Finset.inf_le (f := fun c : S × T => W.cell c.1 c.2) (b := (s,t'))
    (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)

theorem within {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ} (h : Prices d p q)
    (t : T) (j : ℕ) (r : R) (hj : ¬ j < q r t) :
    joint (W.view ρ d p t j) ≤ W.received r := by
  refine le_joint fun s => (joint_le _ s).trans ?_
  unfold view
  split
  · have := h s r t
    exact inf_le_right.trans (mask_le _ _ (by omega))
  · exact W.row_first s r

variable [Fintype Ω] [Law Ω]

/-- The information that sink t obtains about a message, given the earlier messages. -/
def gain (s : S) (t : T) : ℝ :=
  given (W.cell s t) (W.earlier ρ (s,t)) - given (W.cell s t) (W.earlier ρ (s,t) ⊓ W.output t)

theorem gain_nonneg (s : S) (t : T) : 0 ≤ W.gain ρ s t := sub_nonneg.mpr (drop _ inf_le_left)

/-- Independent rows and independent channels, stated through entropies. The numbers m and l
    are the conditional entropies of the link outputs given everything at the sending node. -/
structure Independent (m a : S → R → ℝ) (l b : R → T → ℝ) : Prop where
  rows : ∑ s, H (W.row s) ≤ H (joint W.row)
  first : ∀ s r, given (W.first s r) (W.input s) ≤ m s r
  second : ∀ r t, given (W.second r t) (W.received r) ≤ l r t
  first_total : ∀ s, ∑ r, m s r ≤ given (joint (W.first s)) (W.input s)
  second_total : ∀ t, ∑ r, l r t ≤ given (W.output t) (joint W.row)
  first_cost : ∀ s r, H (W.first s r) ≤ a s r + m s r
  second_cost : ∀ r t, H (W.second r t) ≤ b r t + l r t
  first_pos : ∀ s r, 0 ≤ a s r
  second_pos : ∀ r t, 0 ≤ b r t

variable {W} {ρ}
variable {m a : S → R → ℝ} {l b : R → T → ℝ}
variable {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}

/-- Charges at a source and one level. -/
theorem Independent.source (h : W.Independent m a l b) (hρ : Function.Injective ρ)
    (s : S) (i : ℕ) :
    (∑ t, if i < d s t then given (W.cell s t) (W.earlier ρ (s,t)) -
      given (W.cell s t) (W.beside ρ s t ⊓ W.known p s i) else 0) ≤ layer (p s) (a s) i := by
  have hρ' : Function.Injective fun t => ρ (s,t) := fun t t' e => by
    simpa using hρ e
  have h₁ : (∑ t, if i < d s t then given (W.cell s t) (W.earlier ρ (s,t)) -
      given (W.cell s t) (W.beside ρ s t ⊓ W.known p s i) else 0) ≤
      ∑ t, (given (W.cell s t) (W.beside ρ s t ⊓ ⊤) -
        given (W.cell s t) (W.beside ρ s t ⊓ W.known p s i)) := by
    refine sum_le_sum fun t _ => ?_
    split
    · rw [inf_top_eq]
      exact sub_le_sub_right (drop _ (W.earlier_beside ρ s t)) _
    · exact sub_nonneg.mpr (drop _ (inf_le_inf le_rfl le_top))
  refine h₁.trans ?_
  rw [sum_sub_distrib]
  unfold beside
  rw [chain_order _ hρ', chain_order _ hρ']
  change given (W.input s) ⊤ - given (W.input s) (W.known p s i) ≤ _
  have h₂ : H (W.known p s i) ≤ ∑ r, if i < p s r then a s r + m s r else 0 := by
    refine (subadd _).trans (sum_le_sum fun r _ => ?_)
    split
    · exact h.first_cost s r
    · exact trivial_info.le
  have h₃ : ∑ r, m s r ≤ given (W.known p s i) (W.input s) + ∑ r, if i < p s r then 0 else m s r := by
    refine (h.first_total s).trans ?_
    have hle : W.known p s i ⊓ joint (fun r => if i < p s r then ⊤ else W.first s r) ≤
        joint (W.first s) := by
      refine le_joint fun r => ?_
      by_cases hi : i < p s r
      · exact inf_le_left.trans (mask_le _ _ hi)
      · exact inf_le_right.trans ((joint_le _ r).trans (if_neg hi).le)
    have hm : given (joint (W.first s)) (W.input s) ≤ given (W.known p s i ⊓
        joint (fun r => if i < p s r then ⊤ else W.first s r)) (W.input s) :=
      sub_le_sub_right (mono (inf_le_inf_right _ hle)) _
    refine hm.trans ?_
    rw [inf_comm, chain, add_comm]
    refine add_le_add le_rfl ((drop _ inf_le_right).trans ((upper _ _).trans
      (sum_le_sum fun r _ => ?_)))
    split
    · simp [given]
    · exact h.first s r
  have h₄ : (∑ r, if i < p s r then a s r + m s r else 0) + ∑ r, (if i < p s r then 0 else m s r) =
      layer (p s) (a s) i + ∑ r, m s r := by
    rw [layer, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split <;> ring
  have h₅ : given (W.input s) ⊤ - given (W.input s) (W.known p s i) =
      H (W.known p s i) - given (W.known p s i) (W.input s) := by
    simp only [given, trivial_info, inf_top_eq, inf_comm (W.known p s i)]
    ring
  rw [h₅]
  linarith

/-- Charges at a sink and one level. -/
theorem Independent.sink (h : W.Independent m a l b) (hρ : Function.Injective ρ)
    (hp : Prices d p q) (t : T) (j : ℕ) :
    (∑ s, if j < d s t then
      given (W.cell s t) (W.beside ρ s t ⊓ W.known p s (d s t - 1 - j)) -
        given (W.cell s t) (W.earlier ρ (s,t) ⊓ W.output t) else 0) ≤
      layer (fun r => q r t) (fun r => b r t) j := by
  set L := joint (W.view ρ d p t j) with hL
  let φ : S × T → ℝ := fun c => given (W.cell c.1 c.2) (W.earlier ρ c ⊓ L) -
    given (W.cell c.1 c.2) (W.earlier ρ c ⊓ (W.output t ⊓ L))
  have hφ (c : S × T) : 0 ≤ φ c :=
    sub_nonneg.mpr (drop _ (inf_le_inf le_rfl inf_le_right))
  have h₁ (s : S) : (if j < d s t then
      given (W.cell s t) (W.beside ρ s t ⊓ W.known p s (d s t - 1 - j)) -
        given (W.cell s t) (W.earlier ρ (s,t) ⊓ W.output t) else 0) ≤ φ (s,t) := by
    split
    · rename_i hj
      have hv : W.view ρ d p t j s = W.beside ρ s t ⊓ W.known p s (d s t - 1 - j) := if_pos hj
      rw [← hv]
      refine sub_le_sub ?_ (drop _ (inf_le_inf le_rfl inf_le_left))
      refine (independent_side (split_rows h.rows s) (W.row_cell s t)
        (W.row_view ρ d p t j s) le_rfl).trans (drop _ (le_inf ?_ ?_))
      · refine Finset.le_inf fun c hc => ?_
        by_cases hs : s = c.1
        · subst hs
          refine inf_le_left.trans (hv.le.trans (inf_le_left.trans ?_))
          exact Finset.inf_le (f := W.cell c.1) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩)
        · exact inf_le_right.trans ((other_le _ hs).trans (W.row_cell _ _))
      · refine le_joint fun s' => ?_
        by_cases hs : s = s'
        · exact hs ▸ inf_le_left
        · exact inf_le_right.trans ((other_le _ hs).trans (W.row_view ρ d p t j s'))
    · exact hφ _
  have h₂ : ∑ s, φ (s,t) ≤ ∑ c, φ c := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun s _ => single_le_sum (f := fun t => φ (s,t)) (fun t _ => hφ _) (mem_univ t)
  refine (sum_le_sum fun s _ => h₁ s).trans (h₂.trans ?_)
  simp only [φ, sum_sub_distrib]
  unfold earlier
  rw [chain_order ρ hρ, chain_order ρ hρ]
  set X := (univ : Finset (S × T)).inf fun c => W.cell c.1 c.2 with hX
  have h₃ : given X L - given X (W.output t ⊓ L) =
      given (W.output t) L - given (W.output t) (X ⊓ L) := by
    simp only [given, ← inf_assoc, inf_comm (W.output t) X]
    ring
  have h₄ : joint W.row ≤ X ⊓ L := by
    refine le_inf (Finset.le_inf fun c _ => (joint_le _ c.1).trans (W.row_cell _ _)) ?_
    exact le_joint fun s => (joint_le _ s).trans (W.row_view ρ d p t j s)
  have h₅ : given (W.output t) L ≤ layer (fun r => q r t) (fun r => b r t) j + ∑ r, l r t := by
    rw [layer, ← sum_add_distrib]
    refine (upper _ _).trans (sum_le_sum fun r _ => ?_)
    split
    · exact (at_most _ _).trans (h.second_cost r t)
    · rw [zero_add]
      exact (drop _ (W.within ρ hp t j r ‹_›)).trans (h.second r t)
  rw [h₃]
  linarith [drop (W.output t) h₄, h.second_total t]

/-- The price inequality for the information gained at the sinks. -/
theorem Independent.price (h : W.Independent m a l b) (hρ : Function.Injective ρ)
    (hp : Prices d p q) :
    natCost d (W.gain ρ) ≤ natCost p a + natCost q b := by
  set N := ∑ s, ∑ t, d s t with hN
  have hd (s : S) (t : T) : d s t ≤ N :=
    (single_le_sum (f := d s) (fun _ _ => Nat.zero_le _) (mem_univ t)).trans
      (single_le_sum (f := fun s => ∑ t, d s t) (fun _ _ => Nat.zero_le _) (mem_univ s))
  let g : S → T → ℝ := fun s t => given (W.cell s t) (W.earlier ρ (s,t))
  let e : S → T → ℝ := fun s t => given (W.cell s t) (W.earlier ρ (s,t) ⊓ W.output t)
  let k : S → T → ℕ → ℝ := fun s t i => given (W.cell s t) (W.beside ρ s t ⊓ W.known p s i)
  have h₁ : ∑ s, ∑ t, ∑ i ∈ range (d s t), (g s t - k s t i) ≤ natCost p a := by
    refine sum_le_sum fun s _ => ?_
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun i (_ : i ∈ range N) =>
      h.source (d := d) (p := p) hρ s i).trans (layer_cost (h.first_pos s) (p s) N))
    rw [sum_comm]
    exact sum_congr rfl fun t _ => (pad_sum (fun i => g s t - k s t i) (hd s t)).symm
  have h₂ : ∑ t, ∑ s, ∑ j ∈ range (d s t), (k s t (d s t - 1 - j) - e s t) ≤ natCost q b := by
    have hc : natCost q b = ∑ t, ∑ r, (q r t : ℝ) * b r t := sum_comm
    rw [hc]
    refine sum_le_sum fun t _ => ?_
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun j (_ : j ∈ range N) =>
      h.sink hρ hp t j).trans (layer_cost (fun r => h.second_pos r t) (fun r => q r t) N))
    rw [sum_comm]
    exact sum_congr rfl fun s _ =>
      (pad_sum (fun j => k s t (d s t - 1 - j) - e s t) (hd s t)).symm
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  rw [sum_comm (s := (univ : Finset T)), ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_sub_distrib, sum_sub_distrib, sum_range_reflect (k s t)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  change (d s t : ℝ) * (g s t - e s t) = _
  ring

/-- Theorem 5 for observations with additive entropies. -/
theorem Independent.routing [Nonempty R] (h : W.Independent m a l b)
    (hρ : Function.Injective ρ) : Nonempty (Routing (W.gain ρ) a b) :=
  route (fun s t => W.gain_nonneg ρ s t)
    (integral_to_real (fun s t => W.gain_nonneg ρ s t) h.first_pos h.second_pos
      fun hp => h.price hρ hp)

end Experiment
end Information

#print axioms Information.Experiment.within
#print axioms Information.Experiment.gain_nonneg
#print axioms Information.Experiment.Independent.source
#print axioms Information.Experiment.Independent.sink
#print axioms Information.Experiment.Independent.price
#print axioms Information.Experiment.Independent.routing
