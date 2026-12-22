import Lipschitz
import Rounding

/-! Coding with a rounded routing, and the region of limiting rates. -/

noncomputable section
open scoped Classical Topology
open Finset Real Filter
namespace TwoStage
variable {S R T : Type} [Fintype S] [Fintype R] [Fintype T]
variable {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}

/-- Bits assigned to every path. -/
abbrev PathBits (k : S → T → R → ℕ) (s : S) (t : T) := ∀ r, Fin (k s t r) → Bool

/-- Send every bit on its path. -/
def bitRouter (k : S → T → R → ℕ) : Code (PathBits k) (fun s r => ∀ t, Fin (k s t r) → Bool)
    (fun r t => ∀ s, Fin (k s t r) → Bool) where
  send _ r w t := w t r
  relay _ t y s := y s t
  read _ z s r := z r s
  correct _ _ := rfl

theorem bits_size (k : ℕ) : log (Fintype.card (Fin k → Bool)) = k * log 2 := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [log_pow]

theorem bits_total {I : Type} [Fintype I] (k : I → ℕ) :
    log (Fintype.card (∀ i, Fin (k i) → Bool)) = ∑ i, k i * log 2 := by
  rw [Fintype.card_pi]
  push_cast
  rw [log_prod fun i _ => by simp]
  exact sum_congr rfl fun i _ => by rw [← bits_size]

/-- Every routing gives, for every block length, an error-free code within the link budgets.
    Each message has fewer than |R| bits less than its exact share. -/
theorem rounded_code [Nonempty R] (P : Routing x a b) {n : ℝ} (hn : 0 ≤ n) :
    ∃ k : S → T → R → ℕ,
      (size (fun s r => ∀ t, Fin (k s t r) → Bool) ≤ n • a) ∧
      (size (fun r t => ∀ s, Fin (k s t r) → Bool) ≤ n • b) ∧
      ∀ s t, n * x s t - size (PathBits k) s t ∈ Set.Ico 0 (Fintype.card R * log 2) := by
  obtain ⟨h₁,h₂,h₃⟩ := round_budget P hn (log_pos (by norm_num : (1 : ℝ) < 2))
  refine ⟨payload P n (log 2), fun s r => ?_, fun r t => ?_, fun s t => ?_⟩
  · unfold size
    rw [bits_total]
    exact h₁ s r
  · unfold size
    rw [bits_total]
    exact h₂ r t
  · unfold size
    rw [bits_total]
    exact h₃ s t

omit [Fintype R] in
theorem success_code {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
    [∀ s t, Fintype (X s t)] [∀ s t, Nonempty (X s t)] (C : Code X A B) :
    success C.toAttempt = 1 := by
  have h : 0 < (Fintype.card (Inputs X) : ℝ) := by exact_mod_cast Fintype.card_pos
  have : Fintype.card {x // works C.toAttempt x} = Fintype.card (Inputs X) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv C.correct)
  rw [success, this, div_self h.ne']

/-- A finite code with its message sets and link alphabets. -/
structure Block (S R T : Type) [Fintype S] [Fintype R] [Fintype T] where
  X : S → T → Type
  A : S → R → Type
  B : R → T → Type
  finX : ∀ s t, Fintype (X s t)
  finA : ∀ s r, Fintype (A s r)
  finB : ∀ r t, Fintype (B r t)
  someX : ∀ s t, Nonempty (X s t)
  someA : ∀ s r, Nonempty (A s r)
  someB : ∀ r t, Nonempty (B r t)
  code : Attempt X A B

attribute [instance] Block.finX Block.finA Block.finB Block.someX Block.someA Block.someB

/-- Rates x are limits of the rates of codes that respect the link budgets a and b at
    every block length and whose probability of joint success tends to one. -/
def Achievable (x : S → T → ℝ) (a : S → R → ℝ) (b : R → T → ℝ) : Prop :=
  ∃ C : ℕ → Block S R T,
    (∀ n, size (C n).A ≤ (n : ℝ) • a ∧ size (C n).B ≤ (n : ℝ) • b) ∧
    (∀ s t, Tendsto (fun n => size (C n).X s t / n) atTop (𝓝 (x s t))) ∧
    Tendsto (fun n => success (C n).code) atTop (𝓝 1)

/-- Fractional routing characterizes the limiting rates for vanishing error. -/
theorem achievable_iff [Nonempty R] (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Achievable x a b ↔ Nonempty (Routing x a b) := by
  constructor
  · rintro ⟨C,hC,hr,hs⟩
    rw [← loss_zero_iff hx ha hb]
    refine le_antisymm ?_ (minimum_loss hx ha hb).1.1
    have hchange : Tendsto (fun n : ℕ => change x fun s t => size (C n).X s t / n)
        atTop (𝓝 0) := by
      unfold change
      rw [show (0 : ℝ) = ∑ s : S, ∑ t : T, |x s t - x s t| by simp]
      exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ =>
        (tendsto_const_nhds.sub (hr s t)).abs
    have hlog : Tendsto (fun n => -log (success (C n).code)) atTop (𝓝 0) := by
      have := (continuousAt_log one_ne_zero).tendsto.comp hs
      simpa using this.neg
    have hlim := hlog.add hchange
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [hs.eventually (lt_mem_nhds one_pos), eventually_ge_atTop 1] with n hp hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0 : ℝ) < n := by linarith
    have hr' : (0 : S → T → ℝ) ≤ fun s t => size (C n).X s t / n := fun s t =>
      div_nonneg (log_natCast_nonneg _) hn₀.le
    have h₁ := endpoint_block (C n).code hn₀ hr' (a := a) (b := b) (fun s t => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_div_cancel₀ _ hn₀.ne').le) (hC n).1 (hC n).2
    have h₂ := (log_le_iff_le_exp hp).mpr h₁
    have h₃ := loss_change hr' ha hb hx ha hb
    have h₄ := (minimum_loss hr' ha hb).1.1
    have h₀ (I J : Type) [Fintype I] [Fintype J] (a : I → J → ℝ) : change a a = 0 := by
      simp [change]
    rw [h₀, h₀, add_zero, add_zero] at h₃
    have h₅ := le_mul_of_one_le_left h₄ hn'
    linarith
  · rintro ⟨P⟩
    choose k h₁ h₂ h₃ using fun n : ℕ => rounded_code P (Nat.cast_nonneg (α := ℝ) n)
    refine ⟨fun n => ⟨PathBits (k n), fun s r => ∀ t, Fin (k n s t r) → Bool,
      fun r t => ∀ s, Fin (k n s t r) → Bool, fun _ _ => inferInstance, fun _ _ => inferInstance,
      fun _ _ => inferInstance, fun _ _ => inferInstance, fun _ _ => inferInstance,
      fun _ _ => inferInstance, (bitRouter (k n)).toAttempt⟩, fun n => ⟨h₁ n,h₂ n⟩, fun s t => ?_, ?_⟩
    · have hl : Tendsto (fun n : ℕ => x s t - Fintype.card R * log 2 / n) atTop (𝓝 (x s t)) := by
        simpa using (tendsto_const_nhds (x := x s t)).sub
          (tendsto_const_div_atTop_nhds_zero_nat (Fintype.card R * log 2))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
        linarith [(h₃ n s t).2]
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        rw [div_le_iff₀ hn']
        linarith [(h₃ n s t).1]
    · simp only [success_code]
      exact tendsto_const_nhds

end TwoStage

#print axioms TwoStage.bitRouter
#print axioms TwoStage.rounded_code
#print axioms TwoStage.success_code
#print axioms TwoStage.achievable_iff
