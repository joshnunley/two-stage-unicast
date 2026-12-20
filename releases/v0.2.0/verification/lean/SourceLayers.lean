import Noise

/-! Source layers charge the loss from conditioning on all other rows only below u. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type}
variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]
namespace Diagram
variable (W : Diagram Ω S R T)
variable {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}
variable {u : S → ℕ} {v : T → ℕ}
variable [Fintype Ω]
variable {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}
variable {m : S → R → ℝ} {n : R → T → ℝ}

def residue (p : S → R → ℕ) (u : S → ℕ) (s : S) (t : T) (i : ℕ) : ℝ :=
  given (W.cell s t) (W.side p u s i)

def deficit (x : S → T → ℝ) (m : S → R → ℝ) (s : S) : ℝ :=
  (∑ t, x s t) + (∑ r, m s r) - H (W.row s)

variable [Nonempty Ω]

theorem deficit_pos (hx : ∀ s t, H (W.cell s t) ≤ x s t) (ha : W.First m a) (s : S) :
    0 ≤ W.deficit x m s := by
  have hh : H (W.input s) ≤ ∑ t, x s t :=
    (subadd (W.cell s)).trans (sum_le_sum fun t _ => hx s t)
  have hm := (upper (W.first s) (W.input s)).trans (sum_le_sum fun r _ => ha.noise s r)
  rw [given] at hm
  unfold deficit row
  linarith

theorem row_loss (p : S → R → ℕ) (u : S → ℕ) (s : S) (i : ℕ) :
    H (W.row s) - (if i < u s then TC W.row else 0) ≤
    given (W.row s) (W.side p u s i) + H (W.known p s i) := by
  let k := if i < u s then others W.row s else ⊤
  have hh : H (W.row s) - (if i < u s then TC W.row else 0) ≤ given (W.row s) k := by
    by_cases hi : i < u s
    · simpa only [k,if_pos hi] using loss W.row s
    · simp [k,hi,given]
  have he := chain (W.row s) (W.known p s i) k
  rw [inf_eq_left.mpr (W.row_known p s i)] at he
  rw [he] at hh
  exact hh.trans (add_le_add le_rfl (at_most _ _))

theorem source_layer (hx : ∀ s t, H (W.cell s t) ≤ x s t) (ha : W.First m a)
    (d : S → T → ℕ) (p : S → R → ℕ) (u : S → ℕ) (s : S) (i : ℕ) :
    (∑ t, if i < d s t then x s t - W.residue p u s t i else 0) ≤
      layer (p s) (a s) i + (if i < u s then TC W.row else 0) + W.deficit x m s := by
  calc
    _ ≤ ∑ t, (x s t - W.residue p u s t i) := by
      refine sum_le_sum fun t _ => ?_
      split
      · exact le_rfl
      · exact sub_nonneg.mpr ((at_most _ _).trans (hx s t))
    _ ≤ _ := by
      rw [sum_sub_distrib, deficit]
      have hh := W.row_loss p u s i
      rw [row, chain] at hh
      have hf := W.first_cost ha p u s i
      have hu : given (W.input s) (W.side p u s i) ≤ ∑ t, W.residue p u s t i :=
        upper _ _
      rw [row]
      linarith

def left (x : S → T → ℝ) (d : S → T → ℕ) (p : S → R → ℕ) (u : S → ℕ) (s : S) :=
  ∑ t, ∑ i ∈ range (d s t), (x s t - W.residue p u s t i)

theorem source_total (hx : ∀ s t, H (W.cell s t) ≤ x s t)
    (ha : W.First m a) (h : ∀ s t, d s t ≤ u s + v t) (s : S) :
    W.left x d p u s ≤ (∑ r, (p s r : ℝ) * a s r) + (u s : ℝ) * TC W.row +
      ((∑ z, (u z : ℝ)) + ∑ t, (v t : ℝ)) * W.deficit x m s := by
  let n := u s + ∑ t, v t
  have hn (t : T) : d s t ≤ n :=
    (h s t).trans (Nat.add_le_add_left (one_le_total v t) _)
  have hh := sum_le_sum (s := range n) (fun i _ => W.source_layer hx ha d p u s i)
  rw [sum_comm, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hh
  simp_rw [fun t => pad_sum (fun i => x s t - W.residue p u s t i) (hn t)] at hh
  refine hh.trans (add_le_add (add_le_add (layer_cost (ha.positive s) (p s) n)
    (pad_le _ _ (tc_pos _))) (mul_le_mul_of_nonneg_right ?_ (W.deficit_pos hx ha s)))
  unfold n
  exact_mod_cast Nat.add_le_add_right (one_le_total u s) _

end Diagram
end Information

#print axioms Information.Diagram.deficit_pos
#print axioms Information.Diagram.row_loss
#print axioms Information.Diagram.source_layer
#print axioms Information.Diagram.source_total
