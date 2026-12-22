import Exponent
import Mean

/-! Arimoto's converse for a code with one sender and one decoder. The reference law is the
    product of the output laws that attain the capacities. -/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Real Filter
namespace Channel
open Mean TwoStage
variable {A B : Type} [Fintype A] [Fintype B]

theorem exp_neg_lt {u : ℝ} (hu : 0 < u) : exp (-u) < 1 := by
  rw [← exp_zero]
  exact exp_lt_exp.mpr (neg_lt_zero.mpr hu)

/-- Relative entropy of an output law from a reference law that is positive where it is. -/
def excessLog (w q : B → ℝ) : ℝ := ∑ b, w b * log (w b / q b)

/-- Changing the reference law from the actual output law does not lower the average. -/
theorem reference {W : A → B → ℝ} (hW : IsChannel W) {p : A → ℝ} (hp : IsProb p)
    {q : B → ℝ} (hq : ∀ b, 0 ≤ q b) (ht : ∑ b, q b ≤ 1)
    (hs : ∀ b, q b = 0 → col (drive p W) b = 0) :
    info (drive p W) ≤ ∑ a, p a * excessLog (W a) q := by
  obtain ⟨hl,_⟩ := drive_law hp.nonneg hp.total hW
  have hr (a : A) : Channel.row (drive p W) a = p a := by
    unfold Channel.row drive
    rw [← mul_sum, hW.total, mul_one]
  have hc := col_total hl
  have key : info (drive p W) - ∑ a, p a * excessLog (W a) q ≤
      ∑ a, ∑ b, drive p W a b * (q b / col (drive p W) b - 1) := by
    rw [info_eq hl, ← sum_sub_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [excessLog, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    rw [hr]
    rcases (hl.nonneg a b).eq_or_lt with h | h
    · have h' : p a * W a b = 0 := h.symm
      rw [← h, ← mul_assoc, h']
      simp
    · have hw : 0 < W a b := (hW.nonneg a b).lt_of_ne' fun e => h.ne' (by rw [drive, e, mul_zero])
      have hpa : 0 < p a := (hp.nonneg a).lt_of_ne' fun e => h.ne' (by rw [drive, e, zero_mul])
      have hcb : 0 < col (drive p W) b := h.trans_le (le_col hl a b)
      have hqb : 0 < q b := (hq b).lt_of_ne' fun e => hcb.ne' (hs b e)
      have e₁ : drive p W a b / (p a * col (drive p W) b) = W a b / col (drive p W) b := by
        rw [drive, mul_div_mul_left _ _ hpa.ne']
      have e₂ : log (W a b / col (drive p W) b) - log (W a b / q b) =
          log (q b / col (drive p W) b) := by
        rw [log_div hw.ne' hcb.ne', log_div hw.ne' hqb.ne', log_div hqb.ne' hcb.ne']
        ring
      rw [e₁, ← mul_assoc, show p a * W a b = drive p W a b from rfl, ← mul_sub, e₂]
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hqb hcb)) h.le
  have hz : ∑ a, ∑ b, drive p W a b * (q b / col (drive p W) b - 1) ≤ 0 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ b, (q b - col (drive p W) b) := by
        refine sum_le_sum fun b _ => ?_
        rw [← sum_mul]
        change col (drive p W) b * _ ≤ _
        rcases (col_nonneg hl b).eq_or_lt with h | h
        · rw [← h, zero_mul, sub_zero]; exact hq b
        · rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one]
      _ ≤ 0 := by rw [sum_sub_distrib, hc]; linarith
  linarith

/-- Some input law attains the capacity. -/
theorem capacity_attained [Nonempty A] {W : A → B → ℝ} (hW : IsChannel W) :
    ∃ p : A → ℝ, IsProb p ∧ info (drive p W) = capacity W := by
  have hc : Continuous fun p : A → ℝ => info (drive p W) :=
    continuous_info.comp (by unfold drive; fun_prop)
  obtain ⟨p,hp,hmax⟩ := (isCompact_stdSimplex ℝ A).exists_isMaxOn
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary A)⟩ hc.continuousOn
  refine ⟨p, ⟨hp.1,hp.2⟩, le_antisymm (le_capacity hW hp.1 hp.2) ?_⟩
  refine csSup_le ⟨_,p,hp.1,hp.2,rfl⟩ ?_
  rintro _ ⟨q,h₁,h₂,rfl⟩
  exact hmax (show q ∈ stdSimplex ℝ A from ⟨h₁,h₂⟩)

/-- The output law attaining the capacity is positive wherever some input can lead, and the
    relative entropy of every transition law from it is at most the capacity. -/
theorem capacity_output [Nonempty A] {W : A → B → ℝ} (hW : IsChannel W) :
    ∃ q : B → ℝ, IsProb q ∧ (∀ a b, q b = 0 → W a b = 0) ∧
      ∀ a, excessLog (W a) q ≤ capacity W := by
  obtain ⟨p,hp,he⟩ := capacity_attained hW
  obtain ⟨hl,_⟩ := drive_law hp.nonneg hp.total hW
  let q := col (drive p W)
  have hq : IsProb q := ⟨col_nonneg hl, col_total hl⟩
  -- mix the optimal input with one letter
  let mix (a : A) (ε : ℝ) (b : B) : ℝ := (1 - ε) * q b + ε * W a b
  have hmix (a : A) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) : excessLog (W a) (mix a ε) ≤ capacity W := by
    let p' : A → ℝ := fun x => (1 - ε) * p x + ε * if x = a then 1 else 0
    have hp' : IsProb p' := by
      refine ⟨fun x => add_nonneg (mul_nonneg (by linarith) (hp.nonneg x))
        (mul_nonneg h₀.le (by split <;> norm_num)), ?_⟩
      simp only [p', sum_add_distrib, ← mul_sum, hp.total, sum_ite_eq', mem_univ, if_true]
      ring
    have hc' : col (drive p' W) = mix a ε := by
      funext b
      simp only [col, drive, p', mix, q, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul,
        one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    have hmn (b : B) : 0 ≤ mix a ε b := add_nonneg (mul_nonneg (by linarith) (hq.nonneg b))
      (mul_nonneg h₀.le (hW.nonneg a b))
    have hmt : ∑ b, mix a ε b = 1 := by
      rw [← hc']
      exact col_total (drive_law hp'.nonneg hp'.total hW).1
    have e₁ : info (drive p' W) = ∑ x, p' x * excessLog (W x) (mix a ε) := by
      obtain ⟨hl',_⟩ := drive_law hp'.nonneg hp'.total hW
      rw [info_eq hl']
      refine sum_congr rfl fun x _ => ?_
      rw [excessLog, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [hc', show Channel.row (drive p' W) x = p' x by
        unfold Channel.row drive; rw [← mul_sum, hW.total, mul_one]]
      rcases eq_or_ne (p' x) 0 with h | h
      · rw [drive, h, zero_mul, zero_mul, zero_mul]
      · rw [drive, mul_div_mul_left _ _ h, mul_assoc]
    have e₂ : ∑ x, p' x * excessLog (W x) (mix a ε) =
        (1 - ε) * ∑ x, p x * excessLog (W x) (mix a ε) + ε * excessLog (W a) (mix a ε) := by
      simp only [p', add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_univ, if_true]
    have h₂ := reference hW hp hmn hmt.le fun b h => by
      have h' := (add_eq_zero_iff_of_nonneg (mul_nonneg (by linarith) (hq.nonneg b))
        (mul_nonneg h₀.le (hW.nonneg a b))).mp h
      exact (mul_eq_zero.mp h'.1).resolve_left (by linarith)
    have h₃ := le_capacity hW hp'.nonneg hp'.total
    rw [e₁, e₂] at h₃
    rw [he] at h₂
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1 - ε)
    have h₅ : ε * excessLog (W a) (mix a ε) ≤ ε * capacity W := by linarith
    exact le_of_mul_le_mul_left h₅ h₀
  have hle (b : B) : q b ≤ 1 :=
    (single_le_sum (f := q) (fun b _ => hq.nonneg b) (mem_univ b)).trans hq.total.le
  have hWle (a : A) (b : B) : W a b ≤ 1 :=
    (single_le_sum (f := W a) (fun b _ => hW.nonneg a b) (mem_univ b)).trans (hW.total a).le
  have hsup (a : A) (b : B) (h : q b = 0) : W a b = 0 := by
    by_contra hne
    have hw : 0 < W a b := (hW.nonneg a b).lt_of_ne' hne
    set M := capacity W + ∑ b, negMulLog (W a b)
    let u := (|M| + 1) / W a b
    have hu : 0 < u := div_pos (by positivity) hw
    have h₁ := hmix a (exp_pos (-u)) (exp_neg_lt hu)
    have h₂ : W a b * u ≤ M := by
      have h₃ : W a b * u - ∑ b, negMulLog (W a b) ≤ excessLog (W a) (mix a (exp (-u))) := by
        rw [excessLog, ← sub_nonneg]
        have hs : excessLog (W a) (mix a (exp (-u))) - (W a b * u - ∑ b, negMulLog (W a b)) =
            ∑ c, (W a c * log (W a c / mix a (exp (-u)) c) + negMulLog (W a c)
              - if c = b then W a b * u else 0) := by
          rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_univ b), excessLog]
          ring
        rw [← excessLog, hs]
        refine sum_nonneg fun c _ => ?_
        have hm : W a c ≠ 0 → 0 < mix a (exp (-u)) c := fun hc =>
          add_pos_of_nonneg_of_pos (mul_nonneg
            (sub_nonneg.mpr (exp_neg_lt hu).le) (hq.nonneg c))
            (mul_pos (exp_pos _) ((hW.nonneg a c).lt_of_ne' hc))
        by_cases hcb : c = b
        · subst hcb
          rw [if_pos rfl, log_div hne (hm hne).ne', negMulLog]
          have : mix a (exp (-u)) c = exp (-u) * W a c := by simp [mix, h]
          rw [this, log_mul (exp_pos _).ne' hne, log_exp]
          have hlog : log (W a c) ≤ 0 := log_nonpos hw.le (hWle a c)
          nlinarith
        · rw [if_neg hcb, sub_zero]
          rcases eq_or_ne (W a c) 0 with hc | hc
          · simp [hc]
          · rw [log_div hc (hm hc).ne', negMulLog]
            have hle' : mix a (exp (-u)) c ≤ 1 := by
              have he₁ := (exp_neg_lt hu).le
              have h₄ := mul_le_mul_of_nonneg_left (hle c) (sub_nonneg.mpr he₁)
              have h₅ := mul_le_mul_of_nonneg_left (hWle a c) (exp_pos (-u)).le
              change (1 - exp (-u)) * q c + exp (-u) * W a c ≤ 1
              linarith
            have h₆ := mul_nonneg (hW.nonneg a c) (neg_nonneg.mpr (log_nonpos (hm hc).le hle'))
            linarith
      linarith
    rw [mul_div_cancel₀ _ hne] at h₂
    linarith [le_abs_self M]
  refine ⟨q, hq, hsup, fun a => ?_⟩
  -- let the weight of the single letter tend to zero
  have hlim : Tendsto (fun ε => excessLog (W a) (mix a ε)) (𝓝[>] 0) (𝓝 (excessLog (W a) q)) := by
    refine tendsto_finsetSum _ fun b _ => ?_
    rcases eq_or_ne (W a b) 0 with h | h
    · simp [h]
    · have hqb : q b ≠ 0 := fun e => h (hsup a b e)
      have h₁ : ContinuousAt (fun ε => W a b * log (W a b / mix a ε b)) 0 := by
        have h₂ : mix a 0 b ≠ 0 := by simpa [mix] using hqb
        refine continuousAt_const.mul (ContinuousAt.log (continuousAt_const.div ?_ h₂)
          (div_ne_zero h h₂))
        exact Continuous.continuousAt (by fun_prop)
      have h₃ := h₁.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [mix] using h₃
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
  exact hmix a hε.1 hε.2

/-- Every small enough tilt of the log likelihood ratio has a controlled moment. -/
theorem small_tilt {w q : B → ℝ} (hw : ∑ b, w b = 1) {c : ℝ} (h : excessLog w q < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ b, w b * exp (t * log (w b / q b)) ≤ exp (t * c) := by
  let g : B → ℝ := fun b => log (w b / q b) - c
  have hg : ∑ b, w b * g b < 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hw]
    change excessLog w q - _ < 0
    linarith
  have hd : HasDerivAt (fun t => ∑ b, w b * exp (t * g b)) (∑ b, w b * g b) 0 := by
    refine HasDerivAt.fun_sum fun b _ => ?_
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (g b)).exp).const_mul (w b))
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually (gt_mem_nhds hg)
  have hs' := hs.filter_mono (nhdsWithin_mono (0 : ℝ) fun t (ht : 0 < t) => ne_of_gt ht)
  filter_upwards [hs', self_mem_nhdsWithin] with t ht₁ ht₂
  simp only [zero_add, zero_mul, exp_zero, mul_one, hw, smul_eq_mul] at ht₁
  have h₁ := (mul_neg_iff.mp ht₁).resolve_right fun h =>
    absurd (inv_pos.mpr ht₂) (not_lt.mpr h.1.le)
  have h₂ : ∑ b, w b * exp (t * log (w b / q b)) =
      exp (t * c) * ∑ b, w b * exp (t * g b) := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_left_comm, ← exp_add]
    congr 2
    simp only [g]
    ring
  rw [h₂]
  exact mul_le_of_le_one_right (exp_pos _).le (by linarith [h₁.2])

/-- An output law with density exp ℓ over a reference law and a bounded tilted moment. -/
structure Tilted {Y : Type} [Fintype Y] (t ζ : ℝ) (w q ℓ : Y → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ w y
  density : ∀ y, w y ≠ 0 → w y = q y * exp (ℓ y)
  moment : ∑ y, w y * exp (t * ℓ y) ≤ exp ζ

theorem Tilted.pi {I : Type} [Fintype I] [DecidableEq I] {Y : I → Type} [∀ i, Fintype (Y i)]
    {t : ℝ} {ζ : I → ℝ} {w q ℓ : ∀ i, Y i → ℝ} (h : ∀ i, Tilted t (ζ i) (w i) (q i) (ℓ i)) :
    Tilted t (∑ i, ζ i) (fun y : ∀ i, Y i => ∏ i, w i (y i)) (fun y => ∏ i, q i (y i))
      (fun y => ∑ i, ℓ i (y i)) where
  nonneg y := prod_nonneg fun i _ => (h i).nonneg _
  density y hy := by
    rw [exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (h i).density _ (prod_ne_zero_iff.mp hy i (mem_univ i))
  moment := by
    have e : ∑ y : ∀ i, Y i, (∏ i, w i (y i)) * exp (t * ∑ i, ℓ i (y i)) =
        ∏ i, ∑ b, w i b * exp (t * ℓ i b) := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum, exp_sum, prod_mul_distrib]
    rw [e, exp_sum]
    exact prod_le_prod (fun i _ => sum_nonneg fun b _ => mul_nonneg ((h i).nonneg b)
      (exp_pos _).le) fun i _ => (h i).moment

theorem Tilted.pair {Y Z : Type} [Fintype Y] [Fintype Z] {t ζ ζ' : ℝ} {w q ℓ : Y → ℝ}
    {w' q' ℓ' : Z → ℝ} (h : Tilted t ζ w q ℓ) (h' : Tilted t ζ' w' q' ℓ') :
    Tilted t (ζ + ζ') (fun y : Y × Z => w y.1 * w' y.2) (fun y => q y.1 * q' y.2)
      (fun y => ℓ y.1 + ℓ' y.2) where
  nonneg y := mul_nonneg (h.nonneg _) (h'.nonneg _)
  density y hy := by
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hy
    calc
      _ = (q y.1 * exp (ℓ y.1)) * (q' y.2 * exp (ℓ' y.2)) :=
        congrArg₂ (· * ·) (h.density _ h₁) (h'.density _ h₂)
      _ = _ := by rw [exp_add]; ring
  moment := by
    have e : ∑ y : Y × Z, w y.1 * w' y.2 * exp (t * (ℓ y.1 + ℓ' y.2)) =
        (∑ y, w y * exp (t * ℓ y)) * ∑ z, w' z * exp (t * ℓ' z) := by
      rw [Fintype.sum_prod_type, sum_mul_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [mul_add, exp_add]
      ring
    rw [e, exp_add]
    exact mul_le_mul h.moment h'.moment (sum_nonneg fun z _ => mul_nonneg (h'.nonneg z)
      (exp_pos _).le) (exp_pos _).le

/-- The tangent of the power 1 + t at one. -/
theorem tangent {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    (1 + t) * exp v ≤ exp v * exp (t * v) + t := by
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (t * v)) (exp_pos v).le
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-v)) (exp_pos v).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h₂
  nlinarith [mul_le_mul_of_nonneg_left h₂ ht]

/-- Arimoto's bound for equally likely messages, a common reference law and any decoder. -/
theorem arimoto {L Y : Type} [Fintype L] [Nonempty L] [Fintype Y] {t ζ : ℝ} (ht : 0 ≤ t)
    {w : L → Y → ℝ} {q : Y → ℝ} {ℓ : L → Y → ℝ} (hq : IsProb q)
    (h : ∀ m, Tilted t ζ (w m) q (ℓ m)) (read : Y → L) :
    (∑ m, ∑ y, w m y * flag (read y = m)) / Fintype.card L ≤
      exp ((ζ - t * log (Fintype.card L)) / (1 + t)) := by
  have hM : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have h1 : 0 < 1 + t := by linarith
  set M : ℝ := ((Fintype.card L : ℕ) : ℝ)
  let κ := (ζ + log M) / (1 + t)
  have point (m : L) (y : Y) : (1 + t) * (w m y * flag (read y = m)) ≤
      exp (-(t * κ)) * (w m y * exp (t * ℓ m y)) + t * exp κ * (q y * flag (read y = m)) := by
    have hn : 0 ≤ exp (-(t * κ)) * (w m y * exp (t * ℓ m y)) :=
      mul_nonneg (exp_pos _).le (mul_nonneg ((h m).nonneg y) (exp_pos _).le)
    have hn' : 0 ≤ t * exp κ * (q y * flag (read y = m)) :=
      mul_nonneg (mul_nonneg ht (exp_pos _).le) (mul_nonneg (hq.nonneg y) (flag_nonneg _))
    rcases eq_or_ne (w m y) 0 with hw | hw
    · rw [hw] at hn ⊢
      simp only [zero_mul, mul_zero, zero_add]
      exact hn'
    · by_cases hr : read y = m
      · simp only [flag, if_pos hr, mul_one]
        have e := (h m).density y hw
        have hh := mul_le_mul_of_nonneg_left (tangent ht (ℓ m y - κ))
          (mul_nonneg (hq.nonneg y) (exp_pos κ).le)
        have e₁ : q y * exp κ * ((1 + t) * exp (ℓ m y - κ)) = (1 + t) * w m y := by
          rw [e, exp_sub]
          field_simp
        have e₂ : q y * exp κ * (exp (ℓ m y - κ) * exp (t * (ℓ m y - κ)) + t) =
            exp (-(t * κ)) * (w m y * exp (t * ℓ m y)) + t * exp κ * q y := by
          rw [e, exp_sub, mul_sub, sub_eq_add_neg (t * ℓ m y), exp_add]
          field_simp
        rwa [e₁, e₂] at hh
      · have hf : flag (read y = m) = 0 := if_neg hr
        rw [hf, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
        exact hn
  have total : (1 + t) * ∑ m, ∑ y, w m y * flag (read y = m) ≤
      exp (-(t * κ)) * (M * exp ζ) + t * exp κ := by
    calc
      _ = ∑ m, ∑ y, (1 + t) * (w m y * flag (read y = m)) := by simp_rw [mul_sum]
      _ ≤ ∑ m, ∑ y, (exp (-(t * κ)) * (w m y * exp (t * ℓ m y)) +
          t * exp κ * (q y * flag (read y = m))) :=
        sum_le_sum fun m _ => sum_le_sum fun y _ => point m y
      _ = exp (-(t * κ)) * ∑ m, ∑ y, w m y * exp (t * ℓ m y) +
          t * exp κ * ∑ y, q y * ∑ m, flag (read y = m) := by
        simp_rw [sum_add_distrib, mul_sum]
        congr 1
        exact sum_comm
      _ ≤ _ := by
        have e : ∑ y, q y * ∑ m, flag (read y = m) = 1 := by
          simp only [flag, sum_ite_eq, mem_univ, if_true, mul_one, hq.total]
        rw [e, mul_one]
        gcongr
        refine (sum_le_sum fun m _ => (h m).moment).trans (le_of_eq ?_)
        rw [sum_const, card_univ, nsmul_eq_mul]
  have hκ : (1 + t) * κ = ζ + log M := mul_div_cancel₀ _ h1.ne'
  have e₁ : exp (-(t * κ)) * (M * exp ζ) = exp κ := by
    rw [show M * exp ζ = exp (log M + ζ) by rw [exp_add, exp_log hM], ← exp_add]
    congr 1
    linarith
  rw [e₁, show exp κ + t * exp κ = (1 + t) * exp κ by ring] at total
  have h₂ := le_of_mul_le_mul_left total h1
  rw [div_le_iff₀ hM]
  refine h₂.trans (le_of_eq ?_)
  nth_rw 2 [← exp_log hM]
  rw [← exp_add]
  congr 1
  simp only [κ]
  field_simp
  ring

end Channel

#print axioms Channel.reference
#print axioms Channel.capacity_attained
#print axioms Channel.capacity_output
#print axioms Channel.small_tilt
#print axioms Channel.Tilted.pi
#print axioms Channel.Tilted.pair
#print axioms Channel.tangent
#print axioms Channel.arimoto
