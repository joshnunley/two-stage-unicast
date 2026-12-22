import Channel
import Deviation
import Greedy

/-! Achievability over one memoryless channel. For any allowed joint law there are
    codes at rates below its mutual information whose correct decoding probability,
    for every label, has exponent at most the divergence of that law. -/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Real Filter
namespace Channel
variable {A B : Type} [Fintype A] [Fintype B] {Q W : A → B → ℝ}

/-- The conditional law of the output. It vanishes on inputs of probability zero. -/
def cond (Q : A → B → ℝ) (a : A) (b : B) : ℝ := Q a b / row Q a

theorem cond_nonneg (h : IsLaw Q) (a : A) (b : B) : 0 ≤ cond Q a b :=
  _root_.div_nonneg (h.nonneg a b) (row_nonneg h a)

omit [Fintype A] in
theorem cond_total (Q : A → B → ℝ) (a : A) : ∑ b, cond Q a b ≤ 1 := by
  unfold cond
  rw [← sum_div]
  exact div_self_le_one _

theorem row_cond (h : IsLaw Q) (a : A) (b : B) : row Q a * cond Q a b = Q a b := by
  by_cases hr : row Q a = 0
  · rw [hr, zero_mul]
    exact le_antisymm (h.nonneg a b) ((le_row h a b).trans hr.le)
  · exact mul_div_cancel₀ _ hr

theorem cond_pos (h : IsLaw Q) {a : A} {b : B} (hq : 0 < Q a b) : 0 < cond Q a b :=
  div_pos hq (hq.trans_le (le_row h a b))

/-- Log likelihood ratio of the output marginal against the conditional law. -/
def leak (Q : A → B → ℝ) (w : A × B) : ℝ := log (col Q w.2 / cond Q w.1 w.2)

/-- Log likelihood ratio of the conditional law against the channel. -/
def excess (Q W : A → B → ℝ) (w : A × B) : ℝ := log (cond Q w.1 w.2 / W w.1 w.2)

theorem mean_leak (h : IsLaw Q) : ∑ w : A × B, Q w.1 w.2 * leak Q w = -info Q := by
  rw [info_eq h, Fintype.sum_prod_type, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases (h.nonneg a b).eq_or_lt with hq | hq
  · simp [← hq]
  · have hr := (hq.trans_le (le_row h a b)).ne'
    have hc := (hq.trans_le (le_col h a b)).ne'
    simp only [leak, cond]
    rw [log_div hc (div_ne_zero hq.ne' hr), log_div hq.ne' hr,
      log_div hq.ne' (mul_ne_zero hr hc), log_mul hr hc]
    ring

theorem mean_excess (h : IsLaw Q) (hs : Supported Q W) :
    ∑ w : A × B, Q w.1 w.2 * excess Q W w = kl Q W := by
  rw [kl_eq h hs, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [excess, cond, div_div]

variable {n : ℕ}

/-- Pairs of words with typical likelihood ratios. -/
def Typical (Q W : A → B → ℝ) (i d : ℝ) (a : Fin n → A) (b : Fin n → B) : Prop :=
  (∀ j, 0 < Q (a j) (b j)) ∧ ∑ j, leak Q (a j, b j) < n * -i ∧
    ∑ j, excess Q W (a j, b j) < n * d

theorem typical_output (h : IsLaw Q) {i d : ℝ} {a : Fin n → A} {b : Fin n → B}
    (ht : Typical Q W i d a b) :
    ∏ j, col Q (b j) ≤ exp (-(n * i)) * ∏ j, cond Q (a j) (b j) := by
  have hc (j : Fin n) := cond_pos h (ht.1 j)
  rw [← div_le_iff₀ (prod_pos fun j _ => hc j), ← prod_div_distrib]
  have hp (j : Fin n) : 0 < col Q (b j) / cond Q (a j) (b j) :=
    div_pos ((ht.1 j).trans_le (le_col h _ _)) (hc j)
  rw [← log_le_iff_le_exp (prod_pos fun j _ => hp j), log_prod fun j _ => (hp j).ne']
  have := ht.2.1.le
  simp only [leak] at this
  linarith

theorem typical_channel (h : IsLaw Q) (hW : IsChannel W) (hs : Supported Q W) {i d : ℝ}
    {a : Fin n → A} {b : Fin n → B} (ht : Typical Q W i d a b) :
    exp (-(n * d)) * ∏ j, cond Q (a j) (b j) ≤ ∏ j, W (a j) (b j) := by
  have hc (j : Fin n) := cond_pos h (ht.1 j)
  have hw (j : Fin n) : 0 < W (a j) (b j) :=
    (hW.nonneg _ _).lt_of_ne' fun e => (ht.1 j).ne' (hs _ _ e)
  have hp (j : Fin n) : 0 < cond Q (a j) (b j) / W (a j) (b j) := div_pos (hc j) (hw j)
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), ← div_le_iff₀ (prod_pos fun j _ => hw j),
    ← prod_div_distrib, ← log_le_iff_le_exp (prod_pos fun j _ => hp j),
    log_prod fun j _ => (hp j).ne']
  exact ht.2.2.le

omit [Fintype B] in
theorem words (f : A → B → ℝ) (b : Fin n → B) :
    ∑ a : Fin n → A, ∏ j, f (a j) (b j) = ∏ j, ∑ α, f α (b j) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- Typical pairs have probability close to one. -/
theorem typical_mass (h : IsLaw Q) (hs : Supported Q W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 3 / 4 ≤ ∑ a : Fin n → A, (∏ j, row Q (a j)) *
      ∑ b with Typical Q W (info Q - ε) (kl Q W + ε) a b, ∏ j, cond Q (a j) (b j) := by
  have hQ (w : A × B) : 0 ≤ Q w.1 w.2 := h.nonneg _ _
  have ht : ∑ w : A × B, Q w.1 w.2 = 1 := by rw [Fintype.sum_prod_type]; exact h.total
  obtain ⟨θ₁,h₁,h₁',hb₁⟩ := deviation (fun w : A × B => Q w.1 w.2) (leak Q) hQ ht
    (c := -(info Q - ε)) (by rw [mean_leak h]; linarith)
  obtain ⟨θ₂,h₂,h₂',hb₂⟩ := deviation (fun w : A × B => Q w.1 w.2) (excess Q W) hQ ht
    (c := kl Q W + ε) (by rw [mean_excess h hs]; linarith)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₁').add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₂ h₂')
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
  have b₁ := hb₁ n
  have b₂ := hb₂ n
  rw [sum_filter] at b₁ b₂
  have hone : ∑ w : Fin n → A × B, ∏ j, Q (w j).1 (w j).2 = 1 := by
    rw [sum_words n (fun w : A × B => Q w.1 w.2), ht, one_pow]
  have hsplit : (1 : ℝ) ≤ (∑ w : Fin n → A × B,
      if Typical Q W (info Q - ε) (kl Q W + ε) (fun j => (w j).1) (fun j => (w j).2) then
        ∏ j, Q (w j).1 (w j).2 else 0) + θ₁ ^ n + θ₂ ^ n := by
    rw [← hone]
    refine le_trans ?_ (add_le_add (add_le_add le_rfl b₁) b₂)
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    have hp : 0 ≤ ∏ j, Q (w j).1 (w j).2 := prod_nonneg fun j _ => hQ _
    by_cases hz : ∀ j, 0 < Q (w j).1 (w j).2
    · by_cases c₁ : n * -(info Q - ε) ≤ ∑ j, leak Q (w j)
      · rw [if_pos c₁]
        have : 0 ≤ if n * (kl Q W + ε) ≤ ∑ j, excess Q W (w j) then
          ∏ j, Q (w j).1 (w j).2 else 0 := by split <;> simp [hp]
        have : 0 ≤ if Typical Q W (info Q - ε) (kl Q W + ε) (fun j => (w j).1)
          (fun j => (w j).2) then ∏ j, Q (w j).1 (w j).2 else 0 := by split <;> simp [hp]
        linarith
      · by_cases c₂ : n * (kl Q W + ε) ≤ ∑ j, excess Q W (w j)
        · rw [if_neg c₁, if_pos c₂]
          have : 0 ≤ if Typical Q W (info Q - ε) (kl Q W + ε) (fun j => (w j).1)
            (fun j => (w j).2) then ∏ j, Q (w j).1 (w j).2 else 0 := by split <;> simp [hp]
          linarith
        · rw [if_pos ⟨hz,not_le.mp c₁,not_le.mp c₂⟩, if_neg c₁, if_neg c₂]
          linarith
    · push Not at hz
      obtain ⟨j,hj⟩ := hz
      have h0 : ∏ j, Q (w j).1 (w j).2 = 0 :=
        prod_eq_zero (mem_univ j) (le_antisymm hj (hQ _))
      simp [h0]
  have heq : ∑ a : Fin n → A, (∏ j, row Q (a j)) *
      ∑ b with Typical Q W (info Q - ε) (kl Q W + ε) a b, ∏ j, cond Q (a j) (b j) =
      ∑ w : Fin n → A × B,
        if Typical Q W (info Q - ε) (kl Q W + ε) (fun j => (w j).1) (fun j => (w j).2) then
          ∏ j, Q (w j).1 (w j).2 else 0 := by
    let e : (Fin n → A × B) ≃ (Fin n → A) × (Fin n → B) := Equiv.arrowProdEquivProdArrow _ _ _
    refine Eq.trans ?_ (Fintype.sum_equiv e (fun w =>
      if Typical Q W (info Q - ε) (kl Q W + ε) (fun j => (w j).1) (fun j => (w j).2) then
        ∏ j, Q (w j).1 (w j).2 else 0) (fun p : (Fin n → A) × (Fin n → B) =>
      if Typical Q W (info Q - ε) (kl Q W + ε) p.1 p.2 then
        ∏ j, Q (p.1 j) (p.2 j) else 0) (fun w => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    split
    · rw [← prod_mul_distrib]
      exact prod_congr rfl fun j _ => row_cond h _ _
    · rw [mul_zero]
  rw [heq]
  linarith

/-- Codes for one channel at any allowed joint law. The bound holds for every label. -/
theorem point_to_point (hW : IsChannel W) (h : IsLaw Q) (hs : Supported Q W) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ exp (n * (info Q - ε)) →
      ∃ (c : ℕ → Fin n → A) (dec : (Fin n → B) → ℕ), ∀ i < k,
        exp (-(n * (kl Q W + ε))) ≤ ∑ b with dec b = i, ∏ j, W (c i j) (b j) := by
  have hε' : 0 < ε / 2 := by linarith
  have hlarge : ∀ᶠ n : ℕ in atTop, log 4 ≤ n * (ε / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hε').eventually_ge_atTop _
  filter_upwards [typical_mass h hs hε', hlarge] with n hn hn' k hk
  have hsmall : exp (-(n * (ε / 2))) ≤ 1 / 4 := by
    rw [show (1 : ℝ) / 4 = exp (-log 4) by rw [exp_neg, exp_log (by norm_num)]; norm_num]
    exact exp_le_exp.mpr (neg_le_neg hn')
  have hkβ : (k : ℝ) * exp (-(n * (info Q - ε / 2))) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans ?_
    rw [← exp_add, show n * (info Q - ε) + -(n * (info Q - ε / 2)) = -(n * (ε / 2)) by ring]
    linarith
  obtain ⟨c,dec,hc,-⟩ := greedy (fun a : Fin n → A => ∏ j, row Q (a j))
    (fun a b => ∏ j, cond Q (a j) (b j)) (Typical Q W (info Q - ε / 2) (kl Q W + ε / 2))
    (fun a => prod_nonneg fun j _ => row_nonneg h _)
    (by rw [sum_words n (Channel.row Q)]; simp [Channel.row, h.total])
    (fun a b => prod_nonneg fun j _ => cond_nonneg h _ _)
    (fun a => by
      rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) (fun j => cond Q (a j))]
      exact prod_le_one (fun j _ => sum_nonneg fun b _ => cond_nonneg h _ _)
        fun j _ => cond_total Q _)
    (exp_pos _).le hn
    (fun a b hab => by
      refine le_trans (le_of_eq ?_) (typical_output h hab)
      simp_rw [← prod_mul_distrib, row_cond h]
      exact words Q b) k hkβ
  refine ⟨c,dec,fun i hi => ?_⟩
  calc
    exp (-(n * (kl Q W + ε))) = exp (-(n * (kl Q W + ε / 2))) * exp (-(n * (ε / 2))) := by
      rw [← exp_add]; congr 1; ring
    _ ≤ exp (-(n * (kl Q W + ε / 2))) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hsmall (exp_pos _).le
    _ ≤ exp (-(n * (kl Q W + ε / 2))) *
        ∑ b with dec b = i ∧ Typical Q W (info Q - ε / 2) (kl Q W + ε / 2) (c i) b,
          ∏ j, cond Q (c i j) (b j) := mul_le_mul_of_nonneg_left (hc i hi) (exp_pos _).le
    _ ≤ ∑ b with dec b = i ∧ Typical Q W (info Q - ε / 2) (kl Q W + ε / 2) (c i) b,
          ∏ j, W (c i j) (b j) := by
      rw [mul_sum]
      exact sum_le_sum fun b hb => typical_channel h hW hs (mem_filter.mp hb).2.2
    _ ≤ ∑ b with dec b = i, ∏ j, W (c i j) (b j) :=
      sum_le_sum_of_subset_of_nonneg
        (fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.1⟩)
        fun b _ _ => prod_nonneg fun j _ => hW.nonneg _ _

/-- The same codes with an arbitrary finite set of labels. A single label needs no rate. -/
theorem link_code (hW : IsChannel W) (h : IsLaw Q) (hs : Supported Q W) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Type) [Fintype P] [Nonempty P],
      (Fintype.card P = 1 ∨ (Fintype.card P : ℝ) ≤ exp (n * (info Q - ε))) →
      ∃ (enc : P → Fin n → A) (dec : (Fin n → B) → P), ∀ m,
        exp (-(n * (kl Q W + ε))) ≤ ∑ b with dec b = m, ∏ j, W (enc m j) (b j) := by
  have hA : Nonempty A := by
    by_contra! he
    have := h.total
    simp at this
  filter_upwards [point_to_point hW h hs hε] with n hn P _ _ hP
  rcases hP with hP | hP
  · obtain ⟨m₀,hm₀⟩ := Fintype.card_eq_one_iff.mp hP
    refine ⟨fun _ _ => Classical.arbitrary A, fun _ => m₀, fun m => ?_⟩
    rw [filter_true_of_mem fun _ _ => (hm₀ m).symm,
      ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
        (fun _ : Fin n => W (Classical.arbitrary A))]
    simp only [hW.total, prod_const_one]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (Nat.cast_nonneg n) (add_nonneg (kl_nonneg h hW hs) hε.le)))
  · obtain ⟨c,dec,hc⟩ := hn (Fintype.card P) hP
    let e := Fintype.equivFin P
    refine ⟨fun m => c (e m), fun b => if hb : dec b < Fintype.card P then e.symm ⟨dec b,hb⟩
      else Classical.arbitrary P, fun m => ?_⟩
    refine (hc (e m) (e m).isLt).trans (sum_le_sum_of_subset_of_nonneg (fun b hb => ?_)
      fun b _ _ => prod_nonneg fun j _ => hW.nonneg _ _)
    have hb' := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    beta_reduce
    rw [dif_pos (hb' ▸ (e m).isLt)]
    exact e.symm_apply_eq.mpr (Fin.ext hb')

end Channel

#print axioms Channel.mean_leak
#print axioms Channel.mean_excess
#print axioms Channel.typical_output
#print axioms Channel.typical_channel
#print axioms Channel.typical_mass
#print axioms Channel.point_to_point
#print axioms Channel.link_code
