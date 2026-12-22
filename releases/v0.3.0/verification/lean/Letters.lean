import Gibbs
import Channel

/-! A block of channel uses is compared with the law of one letter at a uniform
    random position. No independence between the positions is assumed. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type} [Fintype Ω] [Law Ω]
open Law Channel
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

/-- The law of input and output letter at a uniform position in the block. -/
def letters (a : Ω → Fin n → A) (y : Ω → Fin n → B) (α : A) (β : B) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, dist (fun ω => (a ω i, y ω i)) (α,β)

variable (a : Ω → Fin n → A) (y : Ω → Fin n → B)

theorem mean_letters (hn : 0 < n) (g : A → B → ℝ) :
    ∑ ω, prob ω * ∑ i, g (a ω i) (y ω i) = n * ∑ α, ∑ β, letters a y α β * g α β := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h (i : Fin n) := mean_dist (fun ω => (a ω i, y ω i)) (fun p => g p.1 p.2)
  simp_rw [mul_sum (s := (univ : Finset (Fin n)))]
  rw [sum_comm]
  simp_rw [h, Fintype.sum_prod_type]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul, letters]
  field_simp

theorem letters_law (hn : 0 < n) : IsLaw (letters a y) where
  nonneg α β := mul_nonneg (by positivity) (sum_nonneg fun i _ => dist_nonneg _ _)
  total := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h := mean_letters a y hn (fun _ _ => 1)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    rw [← sum_mul, total, one_mul] at h
    exact (mul_left_cancel₀ hn' (by rw [mul_one]; exact h)).symm

omit [Fintype A] [Fintype B] in
theorem letters_supported (W : A → B → ℝ)
    (h : ∀ ω, 0 < prob ω → ∀ i, W (a ω i) (y ω i) ≠ 0) : Supported (letters a y) W := by
  intro α β hw
  unfold letters
  rw [mul_eq_zero]
  right
  refine sum_eq_zero fun i _ => dist_zero _ fun ω hω => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hω
  by_contra hp
  exact h ω ((nonneg ω).lt_of_ne' hp) i hw

omit [Fintype A] [Fintype B] in
theorem letters_pos (hn : 0 < n) {ω : Ω} (h : 0 < prob ω) (i : Fin n) :
    0 < letters a y (a ω i) (y ω i) := by
  refine mul_pos (by positivity) ?_
  exact (dist_pos (fun ω => (a ω i, y ω i)) h).trans_le
    (single_le_sum (f := fun j => dist (fun ω => (a ω j, y ω j)) (a ω i, y ω i))
      (fun j _ => dist_nonneg _ _) (mem_univ i))

/-- Conditional entropy of the output block given any information that
    determines the input block. -/
theorem block_noise (hn : 0 < n) (U : Setoid Ω) (hU : U ≤ Setoid.ker a) :
    given (Setoid.ker y) U ≤ n * noise (letters a y) := by
  have hQ := letters_law a y hn
  let κ : A → B → ℝ := fun α β => letters a y α β / row (letters a y) α
  have hκ (α : A) (β : B) : 0 ≤ κ α β :=
    _root_.div_nonneg (hQ.nonneg α β) (row_nonneg hQ α)
  have hκ' (α : A) : ∑ β, κ α β ≤ 1 := by
    unfold κ
    rw [← sum_div]
    exact div_self_le_one _
  have hp (ω : Ω) (h : 0 < prob ω) (i : Fin n) : 0 < κ (a ω i) (y ω i) :=
    div_pos (letters_pos a y hn h i)
      ((letters_pos a y hn h i).trans_le (le_row hQ _ _))
  refine (gibbs y U (fun ω β => ∏ i, κ (a ω i) (β i))
    (fun ω β => prod_nonneg fun i _ => hκ _ _) (fun ω => ?_) (fun x z h => ?_)
    (fun ω h => prod_pos fun i _ => hp ω h i)).trans (le_of_eq ?_)
  · rw [← Fintype.piFinset_univ, ← prod_univ_sum]
    exact prod_le_one (fun i _ => sum_nonneg fun β _ => hκ _ β) (fun i _ => hκ' _)
  · rw [show a x = a z from Setoid.le_def.mp hU h]
  · have hl : ∑ ω, prob ω * log (∏ i, κ (a ω i) (y ω i)) =
        ∑ ω, prob ω * ∑ i, log (κ (a ω i) (y ω i)) := by
      refine sum_congr rfl fun ω _ => ?_
      rcases (nonneg ω).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [log_prod fun i _ => (hp ω h i).ne']
    rw [hl, mean_letters a y hn (fun α β => log (κ α β)), noise_eq hQ]
    ring

/-- Entropy of the output block. -/
theorem block_out (hn : 0 < n) : H (Setoid.ker y) ≤ n * out (letters a y) := by
  have hQ := letters_law a y hn
  have hp (ω : Ω) (h : 0 < prob ω) (i : Fin n) : 0 < col (letters a y) (y ω i) :=
    (letters_pos a y hn h i).trans_le (le_col hQ _ _)
  refine (gibbs_top y (fun β => ∏ i, col (letters a y) (β i))
    (fun β => prod_nonneg fun i _ => col_nonneg hQ _) ?_
    (fun ω h => prod_pos fun i _ => hp ω h i)).trans (le_of_eq ?_)
  · rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) (fun _ => col (letters a y)),
      col_total hQ]
    simp
  · have hl : ∑ ω, prob ω * log (∏ i, col (letters a y) (y ω i)) =
        ∑ ω, prob ω * ∑ i, log (col (letters a y) (y ω i)) := by
      refine sum_congr rfl fun ω _ => ?_
      rcases (nonneg ω).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [log_prod fun i _ => (hp ω h i).ne']
    rw [hl, mean_letters a y hn (fun _ β => log (col (letters a y) β)), out_eq]
    ring

/-- The mean log transition probability of the block, for a law using
    only transitions of positive probability. -/
theorem block_likelihood (hn : 0 < n) (W : A → B → ℝ)
    (h : ∀ ω, 0 < prob ω → ∀ i, W (a ω i) (y ω i) ≠ 0) :
    -∑ ω, prob ω * log (∏ i, W (a ω i) (y ω i)) =
      n * noise (letters a y) + n * kl (letters a y) W := by
  have hl : ∑ ω, prob ω * log (∏ i, W (a ω i) (y ω i)) =
      ∑ ω, prob ω * ∑ i, log (W (a ω i) (y ω i)) := by
    refine sum_congr rfl fun ω _ => ?_
    rcases (nonneg ω).eq_or_lt with hz | hz
    · rw [← hz, zero_mul, zero_mul]
    · rw [log_prod fun i _ => h ω hz i]
  rw [hl, mean_letters a y hn (fun α β => log (W α β)), kl]
  simp only [mul_neg, sum_neg_distrib]
  ring

end Information

#print axioms Information.letters
#print axioms Information.mean_letters
#print axioms Information.letters_law
#print axioms Information.letters_supported
#print axioms Information.block_noise
#print axioms Information.block_out
#print axioms Information.block_likelihood
