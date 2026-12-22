import Achieve
import Coding
import Exponent
import Rounding

/-! The exact exponent with one source or one sink. -/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Real Filter
namespace TwoStage
open Channel

variable {S R T : Type}
variable {X : S → T → Type} {A Y : S → R → Type} {B Z : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ s r, Fintype (Y s r)]
variable [∀ r t, Fintype (B r t)] [∀ r t, Fintype (Z r t)]

/-- The largest joint success over all codes with the given messages and links. -/
def best (X : S → T → Type) [∀ s t, Fintype (X s t)] (K : Links A Y B Z) : ℝ :=
  ⨆ C : NoisyCode X A Y B Z, noisySuccess K C

variable {K : Links A Y B Z} {r : S → T → ℝ}

omit [(s : S) → (r : R) → Fintype (A s r)] [(r : R) → (t : T) → Fintype (B r t)] in
theorem le_best [∀ s t, Nonempty (X s t)] (hK : K.Valid) (C : NoisyCode X A Y B Z) :
    noisySuccess K C ≤ best X K :=
  le_ciSup (f := fun C : NoisyCode X A Y B Z => noisySuccess K C)
    ⟨1, by rintro _ ⟨C,rfl⟩; exact reliability_le_one hK flat_independent C⟩ C

omit [Fintype S] [Fintype R] [Fintype T] [∀ s r, Fintype (Y s r)] [∀ r t, Fintype (B r t)]
  [∀ r t, Fintype (Z r t)] [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] in
theorem codes_nonempty [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)]
    [∀ r t, Nonempty (B r t)] : Nonempty (NoisyCode X A Y B Z) :=
  ⟨⟨fun _ _ _ => Classical.arbitrary _, fun _ _ _ => Classical.arbitrary _,
    fun _ _ _ => Classical.arbitrary _⟩⟩

/-- Some code attains the largest joint success. -/
theorem best_attained [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)]
    [∀ r t, Nonempty (B r t)] (K : Links A Y B Z) :
    ∃ C : NoisyCode X A Y B Z, noisySuccess K C = best X K := by
  have := codes_nonempty (X := X) (A := A) (Y := Y) (B := B) (Z := Z)
  have : Finite (NoisyCode X A Y B Z) := Finite.of_injective
    (fun C => (C.send, C.relay, C.read)) (by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl)
  exact exists_eq_ciSup_of_finite

/-- The exponent changes by at most the total change of the rates. -/
theorem exponent_change [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (hK : K.Valid) {r r' : S → T → ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    exponent K r ≤ exponent K r' + change r r' := by
  obtain ⟨_,_,_,hmin⟩ := exponent_attained hK hr
  obtain ⟨Q,hQ,he,_⟩ := exponent_attained hK hr'
  obtain ⟨ha,hb⟩ := budgets_nonneg hQ
  have h := loss_change hr' ha hb hr ha hb
  have h₀ (I J : Type) [Fintype I] [Fintype J] (a : I → J → ℝ) : change a a = 0 := by
    simp [change]
  rw [h₀, h₀, add_zero, add_zero] at h
  have := hmin Q hQ
  rw [← he]
  unfold objective at *
  linarith

/-- Size of the payload on a path of rate f, at slack ε. -/
def part (n : ℕ) (f ε : ℝ) : ℕ := max 1 ⌊exp (n * (f - ε))⌋₊

theorem part_pos (n : ℕ) (f ε : ℝ) : 0 < part n f ε := lt_max_of_lt_left one_pos

theorem part_small {n : ℕ} {f ε : ℝ} (h : f ≤ ε) : part n f ε = 1 := by
  refine max_eq_left ?_
  have : exp (n * (f - ε)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith))
  exact_mod_cast (Nat.floor_le (exp_pos _).le).trans this

theorem part_large {n : ℕ} {f ε : ℝ} (h : ε ≤ f) : (part n f ε : ℝ) ≤ exp (n * (f - ε)) := by
  unfold part
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (one_le_exp (mul_nonneg (Nat.cast_nonneg n) (by linarith)))
    (Nat.floor_le (exp_pos _).le)

theorem part_lower (n : ℕ) (f ε : ℝ) : n * (f - ε) - log 2 ≤ log (part n f ε) := by
  rw [← log_exp (n * (f - ε)), ← log_div (exp_pos _).ne' (by norm_num)]
  refine log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ part n f ε := by exact_mod_cast part_pos n f ε
  have h₂ : (⌊exp (n * (f - ε))⌋₊ : ℝ) ≤ part n f ε := by exact_mod_cast le_max_right _ _
  have h₃ := Nat.lt_floor_add_one (exp (n * (f - ε)))
  linarith

/-- Payloads of several paths with total rate at most c either are trivial or have
    total size at most the exponential of n times c minus the slack. -/
theorem parts_total {I : Type} [Fintype I] (n : ℕ) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) {ε c : ℝ}
    (hε : 0 ≤ ε) (h : ∑ i, f i ≤ c) :
    (∏ i, part n (f i) ε = 1) ∨ ((∏ i, part n (f i) ε : ℕ) : ℝ) ≤ exp (n * (c - ε)) := by
  by_cases hs : ∀ i, f i ≤ ε
  · exact Or.inl (prod_eq_one fun i _ => part_small (hs i))
  · right
    push Not at hs
    obtain ⟨j,hj⟩ := hs
    have hp (i : I) : (part n (f i) ε : ℝ) ≤ exp (n * (f i - if i = j then ε else 0)) := by
      by_cases hi : f i ≤ ε
      · rw [part_small hi, Nat.cast_one]
        refine one_le_exp (mul_nonneg (Nat.cast_nonneg n) ?_)
        split
        · subst_vars; linarith
        · simpa using hf i
      · refine (part_large (not_le.mp hi).le).trans (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
        split <;> linarith
    push_cast
    refine (prod_le_prod (fun i _ => Nat.cast_nonneg _) fun i _ => hp i).trans ?_
    rw [← exp_sum, ← mul_sum, sum_sub_distrib]
    simp only [sum_ite_eq', mem_univ, if_true]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))

variable {M : ℕ → S → T → Type} [∀ n s t, Fintype (M n s t)] [∀ n s t, Nonempty (M n s t)]

/-- For each allowed choice of laws and each partial routing at their informations there are
    codes with exponent at most total divergence plus total lost rate. -/
theorem achieve (hK : K.Valid) {Q : LinkLaws A Y B Z} (hQ : Q ∈ Allowed K) {g : ℝ}
    (P : PartialRouting r (firstInfo Q) (secondInfo Q) g)
    (hM : ∀ s t, Tendsto (fun n : ℕ => size (M n) s t / n) atTop (𝓝 (r s t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ C : NoisyCode (M n) (Letters n A) (Letters n Y) (Letters n B)
      (Letters n Z), exp (-(n * (divergence K Q + (∑ s, ∑ t, P.lost s t) + ε))) ≤
        noisySuccess (K.power n) C := by
  set c₀ : ℝ := (Fintype.card S * Fintype.card T : ℝ) + Fintype.card S * Fintype.card T *
    Fintype.card R + Fintype.card S * Fintype.card R + Fintype.card R * Fintype.card T with hc₀
  have hc₀' : 0 ≤ c₀ := by positivity
  set η : ℝ := ε / (2 * (c₀ + 1)) with hη
  have hη' : 0 < η := by positivity
  have hηε : c₀ * η ≤ ε / 2 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hrate (s : S) (t : T) : ∀ᶠ n : ℕ in atTop, |size (M n) s t / n - r s t| < η := by
    have := Metric.tendsto_nhds.mp (hM s t) η hη'
    simpa [Real.dist_eq] using this
  have hconst : ∀ᶠ n : ℕ in atTop,
      Fintype.card S * Fintype.card T * Fintype.card R * log 2 ≤ n * (ε / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)).eventually_ge_atTop _
  filter_upwards [eventually_all.mpr fun s => eventually_all.mpr fun t => hrate s t,
    eventually_all.mpr fun s => eventually_all.mpr fun r =>
      link_code (hK.first s r) (hQ.1 s r).1 (hQ.1 s r).2 hη',
    eventually_all.mpr fun r => eventually_all.mpr fun t =>
      link_code (hK.second r t) (hQ.2 r t).1 (hQ.2 r t).2 hη', hconst, eventually_gt_atTop 0]
    with n hn₁ hn₂ hn₃ hn₄ hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsize (s : S) (t : T) : n * (r s t - η) ≤ size (M n) s t ∧
      size (M n) s t ≤ n * (r s t + η) := by
    have := abs_lt.mp (hn₁ s t)
    have he : size (M n) s t = n * (size (M n) s t / n) := by field_simp
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hn'.le,
      mul_le_mul_of_nonneg_left (by linarith) hn'.le⟩
  let F := fun (s : S) (t : T) (q : R) => Fin (part n (P.plan.flow s t q) η)
  have : ∀ s t q, Nonempty (F s t q) := fun s t q => ⟨⟨0, part_pos _ _ _⟩⟩
  -- the payloads of a message embed into the message set
  have hemb (s : S) (t : T) : ∃ e : (∀ q, F s t q) → M n s t, Function.Injective e := by
    have hcard : Fintype.card (∀ q, F s t q) ≤ Fintype.card (M n s t) := by
      rw [Fintype.card_pi]
      simp only [F, Fintype.card_fin]
      have hd : ∑ q, P.plan.flow s t q ≤ r s t := by
        rw [P.plan.demand]
        exact sub_le_self _ (P.pos s t)
      rcases parts_total n (P.plan.flow s t) (P.plan.nonnegative s t) hη'.le hd with h | h
      · rw [h]; exact Fintype.card_pos
      · have hm : (0 : ℝ) < Fintype.card (M n s t) := by exact_mod_cast Fintype.card_pos
        have := (exp_le_exp.mpr (hsize s t).1).trans (exp_log hm).le
        exact_mod_cast h.trans this
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨e,e.injective⟩
  choose e he using hemb
  -- link codes
  have hfirst (s : S) (q : R) := hn₂ s q (∀ t, F s t q) (by
    rw [Fintype.card_pi]
    simp only [F, Fintype.card_fin]
    exact parts_total n (fun t => P.plan.flow s t q) (fun t => P.plan.nonnegative s t q) hη'.le
      (P.plan.first s q))
  have hsecond (q : R) (t : T) := hn₃ q t (∀ s, F s t q) (by
    rw [Fintype.card_pi]
    simp only [F, Fintype.card_fin]
    exact parts_total n (fun s => P.plan.flow s t q) (fun s => P.plan.nonnegative s t q) hη'.le
      (P.plan.second q t))
  choose enc dec h₁ using hfirst
  choose enc' dec' h₂ using hsecond
  obtain ⟨C,hC⟩ := routed_success (X := M n) (power_valid n hK)
    (⟨enc,dec,enc',dec'⟩ : LinkCodes F (Letters n A) (Letters n Y) (Letters n B) (Letters n Z))
    e he (f := fun s q => exp (-(n * (kl (Q.1 s q) (K.first s q) + η))))
    (g := fun q t => exp (-(n * (kl (Q.2 q t) (K.second q t) + η))))
    (fun s q => (exp_pos _).le) (fun q t => (exp_pos _).le)
    (fun s q m => by convert h₁ s q m; rfl) (fun q t m => by convert h₂ q t m; rfl)
  refine ⟨C, le_trans ?_ hC⟩
  have hratio (s : S) (t : T) : exp (-(n * (P.lost s t + η + Fintype.card R * η) +
      Fintype.card R * log 2)) ≤
      (∏ q, (Fintype.card (F s t q) : ℝ)) / Fintype.card (M n s t) := by
    have hm : (0 : ℝ) < Fintype.card (M n s t) := by exact_mod_cast Fintype.card_pos
    have hp (q : R) : (0 : ℝ) < Fintype.card (F s t q) := by exact_mod_cast Fintype.card_pos
    rw [← le_log_iff_exp_le (div_pos (prod_pos fun q _ => hp q) hm),
      log_div (prod_pos fun q _ => hp q).ne' hm.ne', log_prod fun q _ => (hp q).ne']
    have hl : ∑ q, (n * (P.plan.flow s t q - η) - log 2) ≤
        ∑ q, log (Fintype.card (F s t q) : ℝ) := by
      refine sum_le_sum fun q _ => ?_
      simp only [F, Fintype.card_fin]
      exact part_lower _ _ _
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, P.plan.demand] at hl
    simp only [sum_const, card_univ, nsmul_eq_mul, Pi.sub_apply] at hl
    have := (hsize s t).2
    unfold size at this
    linarith
  calc
    _ ≤ exp ((∑ s, ∑ t, -(n * (P.lost s t + η + Fintype.card R * η) + Fintype.card R * log 2)) +
        ((∑ s, ∑ q, -(n * (kl (Q.1 s q) (K.first s q) + η))) +
          ∑ q, ∑ t, -(n * (kl (Q.2 q t) (K.second q t) + η)))) := by
      refine exp_le_exp.mpr ?_
      simp only [sum_neg_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left hηε hn'.le
      rw [hc₀] at this
      unfold divergence
      nlinarith
    _ = (∏ s, ∏ t, exp (-(n * (P.lost s t + η + Fintype.card R * η) + Fintype.card R * log 2))) *
        ((∏ s, ∏ q, exp (-(n * (kl (Q.1 s q) (K.first s q) + η)))) *
          ∏ q, ∏ t, exp (-(n * (kl (Q.2 q t) (K.second q t) + η)))) := by
      simp only [exp_add, exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (double_le (fun s t => (exp_pos _).le) hratio)
      (mul_nonneg (double_nonneg fun s q => (exp_pos _).le)
        (double_nonneg fun q t => (exp_pos _).le))

/-- The converse bound holds for the best code at every positive block length. -/
theorem best_upper [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    [∀ s t, Nonempty (X s t)] (hK : K.Valid) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    (h : (n : ℝ) • r ≤ size X) : best X (K.power n) ≤ exp (-(n * exponent K r)) := by
  obtain ⟨C,hC⟩ := best_attained (X := X) (K.power n)
  rw [← hC]
  exact noisy_exponent hn hK hr h C

/-- If every lost demand is seen by one endpoint, the exponent of the best code equals the
    minimum in Theorem 4, for message sets of any sizes with limiting rates r. -/
theorem exact_exponent [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (hK : K.Valid) (hr : 0 ≤ r)
    (hone : ∀ (a : S → R → ℝ) (b : R → T → ℝ) (g : ℝ) (P : PartialRouting r a b g),
      ∑ s, ∑ t, P.lost s t ≤ g)
    (hM : ∀ s t, Tendsto (fun n : ℕ => size (M n) s t / n) atTop (𝓝 (r s t))) :
    Tendsto (fun n : ℕ => -log (best (M n) (K.power n)) / n) atTop (𝓝 (exponent K r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Q,hQ,hQ',_⟩ := exponent_attained hK hr
  obtain ⟨ha,hb⟩ := budgets_nonneg hQ
  obtain ⟨_,⟨P⟩⟩ := (minimum_loss hr ha hb).1
  have hlost := hone _ _ _ P
  have hchange : Tendsto (fun n : ℕ => change r fun s t => size (M n) s t / n) atTop (𝓝 0) := by
    unfold change
    rw [show (0 : ℝ) = ∑ s : S, ∑ t : T, |r s t - r s t| by simp]
    exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ =>
      (tendsto_const_nhds.sub (hM s t)).abs
  filter_upwards [achieve hK hQ P hM (half_pos hε), hchange.eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with n ⟨C,hC⟩ hc hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlow := hC.trans (le_best (power_valid n hK) C)
  have hpos := (exp_pos _).trans_le hlow
  have hrn : (0 : S → T → ℝ) ≤ fun s t => size (M n) s t / n := fun s t =>
    div_nonneg (log_natCast_nonneg _) hn'.le
  have hup := best_upper (X := M n) hK hrn hn (fun s t => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (mul_div_cancel₀ _ hn'.ne').le)
  have h₁ := (le_log_iff_exp_le hpos).mpr hlow
  have h₂ := (log_le_iff_le_exp hpos).mpr hup
  have h₃ := exponent_change hK hr hrn
  rw [Real.dist_eq, abs_lt]
  have e₁ : exponent K (fun s t => size (M n) s t / n) ≤ -log (best (M n) (K.power n)) / n := by
    rw [le_div_iff₀ hn']; linarith
  have e₂ : -log (best (M n) (K.power n)) / n ≤
      divergence K Q + (∑ s, ∑ t, P.lost s t) + ε / 2 := by
    rw [div_le_iff₀ hn']; linarith
  rw [← hQ', objective] at *
  constructor <;> linarith

theorem exact_exponent_source [Unique S] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (hK : K.Valid) (hr : 0 ≤ r)
    (hM : ∀ s t, Tendsto (fun n : ℕ => size (M n) s t / n) atTop (𝓝 (r s t))) :
    Tendsto (fun n : ℕ => -log (best (M n) (K.power n)) / n) atTop (𝓝 (exponent K r)) :=
  exact_exponent hK hr (fun _ _ _ P => by simpa using P.sender default) hM

theorem exact_exponent_sink [Unique T] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (hK : K.Valid) (hr : 0 ≤ r)
    (hM : ∀ s t, Tendsto (fun n : ℕ => size (M n) s t / n) atTop (𝓝 (r s t))) :
    Tendsto (fun n : ℕ => -log (best (M n) (K.power n)) / n) atTop (𝓝 (exponent K r)) :=
  exact_exponent hK hr (fun _ _ _ P => by rw [sum_comm]; simpa using P.receiver default) hM

/-- Binary strings of length ⌈n r / log 2⌉ have limiting rate r. -/
theorem bits_rate {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => log (Fintype.card (Fin ⌈n * r / log 2⌉₊ → Bool)) / n) atTop (𝓝 r) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he (n : ℕ) : log (Fintype.card (Fin ⌈n * r / log 2⌉₊ → Bool)) =
      ⌈n * r / log 2⌉₊ * log 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [log_pow]
  simp_rw [he]
  have hu : Tendsto (fun n : ℕ => r + log 2 / n) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).add (tendsto_const_div_atTop_nhds_zero_nat (log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn', mul_comm, ← div_le_iff₀ hl]
    exact Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have := (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hn'.le hr) hl.le)).le
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    calc
      _ ≤ (n * r / log 2 + 1) * log 2 := mul_le_mul_of_nonneg_right this hl.le
      _ = r * n + log 2 := by field_simp

/-- The statement of Section 10 for binary messages. -/
theorem exact_exponent_bits [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]
    (hK : K.Valid) (hr : 0 ≤ r) (h : Fintype.card S = 1 ∨ Fintype.card T = 1) :
    Tendsto (fun n : ℕ => -log (best (fun s t => Fin ⌈n * r s t / log 2⌉₊ → Bool)
      (K.power n)) / n) atTop (𝓝 (exponent K r)) := by
  rcases h with h | h
  · obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h
    exact exact_exponent_source hK hr fun s t => bits_rate (hr s t)
  · obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h
    exact exact_exponent_sink hK hr fun s t => bits_rate (hr s t)

end TwoStage

#print axioms TwoStage.best
#print axioms TwoStage.best_attained
#print axioms TwoStage.exponent_change
#print axioms TwoStage.parts_total
#print axioms TwoStage.achieve
#print axioms TwoStage.best_upper
#print axioms TwoStage.exact_exponent
#print axioms TwoStage.exact_exponent_source
#print axioms TwoStage.exact_exponent_sink
#print axioms TwoStage.bits_rate
#print axioms TwoStage.exact_exponent_bits
