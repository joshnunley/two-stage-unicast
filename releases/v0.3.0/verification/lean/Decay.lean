import Arimoto
import Counting
import Reduction

/-! The second proof of exponential decay for noisy links. The parallel code of (10) is a
    point-to-point code, and Arimoto's bound applies to it with an explicit exponent. -/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Real Filter
namespace TwoStage
open Channel Mean

variable {S R T : Type}
variable {A Y : S → R → Type} {B Z : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s r, Fintype (A s r)] [∀ s r, Fintype (Y s r)]
variable [∀ r t, Fintype (B r t)] [∀ r t, Fintype (Z r t)]
variable {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ} {m : ℕ} {K : Links A Y B Z}

theorem letter_tilted {A B : Type} [Fintype A] [Fintype B] {W : A → B → ℝ} (hW : IsChannel W)
    {q : B → ℝ} (hq : IsProb q) (hs : ∀ a b, q b = 0 → W a b = 0) {t ζ : ℝ} (a : A)
    (h : ∑ b, W a b * exp (t * log (W a b / q b)) ≤ exp ζ) :
    Tilted t ζ (W a) q (fun b => log (W a b / q b)) where
  nonneg := hW.nonneg a
  density b hb := by
    have hqb : q b ≠ 0 := fun e => hb (hs a b e)
    rw [exp_log (div_pos ((hW.nonneg a b).lt_of_ne' hb) ((hq.nonneg b).lt_of_ne' hqb)),
      mul_div_cancel₀ _ hqb]
  moment := h

theorem flat_copies {X : S → T → Type} [∀ s t, Fintype (X s t)] (w : Copies X d) :
    ∏ s, ∏ t, ∏ i, flat X s t (w s t i) = (Fintype.card (Copies X d) : ℝ)⁻¹ := by
  simp [flat, Copies, Fintype.card_pi, prod_inv_distrib]

/-- Prices that rule out the rates r at the Shannon capacities by a margin Δ give the
    exponent of Section 12, with one tilt t for all block lengths, message sets and codes. -/
theorem second_decay [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)] (hK : K.Valid)
    {r : S → T → ℝ} (h : Prices d p q) (hm : 0 < m) (hd : ∀ s t, d s t < m)
    (hp : ∀ s r, p s r < m) (hq : ∀ r t, q r t < m) {Δ : ℝ} (hΔ : 0 < Δ)
    (gap : natCost p (firstCapacity K) + natCost q (secondCapacity K) + Δ ≤ natCost d r) :
    ∃ t : ℝ, 0 < t ∧ ∀ (n : ℕ) (X : S → T → Type) [∀ s t, Fintype (X s t)]
      [∀ s t, Nonempty (X s t)]
      (C : NoisyCode X (Letters n A) (Letters n Y) (Letters n B) (Letters n Z)),
      (n : ℝ) • r ≤ size X → noisySuccess (K.power n) C ≤
        exp (-(n * (t / (1 + t)) * Δ / (2 * m ^ (Fintype.card S * Fintype.card R +
          Fintype.card R * Fintype.card T + Fintype.card S)))) := by
  choose q₁ hq₁ hs₁ hc₁ using fun s r => capacity_output (hK.first s r)
  choose q₂ hq₂ hs₂ hc₂ using fun r t => capacity_output (hK.second r t)
  let N : ℝ := (∑ s, ∑ r, (p s r : ℝ)) + ∑ r, ∑ t, (q r t : ℝ)
  have hN : 0 ≤ N := by positivity
  let ε := Δ / (2 * (N + 1))
  have hε : 0 < ε := by positivity
  have hεN : ε * N ≤ Δ / 2 := by
    have : ε * (N + 1) = Δ / 2 := by simp only [ε]; field_simp
    linarith
  -- one tilt for all letters of all links
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s r a, ∑ b, K.first s r a b *
      exp (t * log (K.first s r a b / q₁ s r b)) ≤ exp (t * (firstCapacity K s r + ε)) :=
    eventually_all.mpr fun s => eventually_all.mpr fun r => eventually_all.mpr fun a =>
      small_tilt ((hK.first s r).total a) ((hc₁ s r a).trans_lt (lt_add_of_pos_right _ hε))
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r t' a, ∑ b, K.second r t' a b *
      exp (t * log (K.second r t' a b / q₂ r t' b)) ≤ exp (t * (secondCapacity K r t' + ε)) :=
    eventually_all.mpr fun r => eventually_all.mpr fun t => eventually_all.mpr fun a =>
      small_tilt ((hK.second r t).total a) ((hc₂ r t a).trans_lt (lt_add_of_pos_right _ hε))
  obtain ⟨t,⟨ht₁,ht₂⟩,ht⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  refine ⟨t, ht, fun n X _ _ C hx => ?_⟩
  obtain ⟨D,hD⟩ := parallel_code (power_valid n hK) (flat_independent (X := X)) C h hm hd hp hq
  -- the reference law and the log likelihood ratio
  let Q₁ : Copies (Letters n Y) p → ℝ := fun y => ∏ s, ∏ r, ∏ i, ∏ k, q₁ s r (y s r i k)
  let Q₂ : Copies (Letters n Z) q → ℝ := fun z => ∏ r, ∏ t, ∏ j, ∏ k, q₂ r t (z r t j k)
  have hQ₁ : IsProb Q₁ := prob_pi fun s => prob_pi fun r => prob_pi fun _ : Fin (p s r) =>
    prob_pi fun _ : Fin n => hq₁ s r
  have hQ₂ : IsProb Q₂ := prob_pi fun r => prob_pi fun t => prob_pi fun _ : Fin (q r t) =>
    prob_pi fun _ : Fin n => hq₂ r t
  let ζ : ℝ := (∑ s, ∑ r, ∑ _i : Fin (p s r), ∑ _k : Fin n, t * (firstCapacity K s r + ε)) +
    ∑ r, ∑ t', ∑ _j : Fin (q r t'), ∑ _k : Fin n, t * (secondCapacity K r t' + ε)
  have hT (w : Copies X d) := (Tilted.pi fun s => Tilted.pi fun r => Tilted.pi
      fun i : Fin (p s r) => Tilted.pi fun k : Fin n =>
        letter_tilted (hK.first s r) (hq₁ s r) (hs₁ s r) _ (ht₁ s r (D.first s r i w k))).pair
    (Tilted.pi fun r => Tilted.pi fun t' => Tilted.pi
      fun j : Fin (q r t') => Tilted.pi fun k : Fin n =>
        letter_tilted (hK.second r t') (hq₂ r t') (hs₂ r t') _ (ht₂ r t' (D.second r t' j w k)))
  have hQ : IsProb fun y : Copies (Letters n Y) p × Copies (Letters n Z) q =>
      Q₁ y.1 * Q₂ y.2 := by
    refine ⟨fun y => mul_nonneg (hQ₁.nonneg _) (hQ₂.nonneg _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, hQ₂.total, mul_one, hQ₁.total]
  have hA := arimoto ht.le hQ hT fun y => D.read y.1 y.2
  have hpar : parallelSuccess (K.power n) (flat X) D ≤
      exp ((ζ - t * log (Fintype.card (Copies X d))) / (1 + t)) := by
    refine le_trans (le_of_eq ?_) hA
    unfold parallelSuccess
    rw [div_eq_inv_mul, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [flat_copies, Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    exact (mul_assoc _ _ _).symm
  have h1 : 0 < 1 + t := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hζ : ζ = t * n * (natCost p (firstCapacity K) + natCost q (secondCapacity K) + ε * N) := by
    simp only [ζ, N, natCost, cost, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
      mul_sum, sum_add_distrib]
    have e₁ : ∀ s r, (p s r : ℝ) * (n * (t * firstCapacity K s r)) =
      t * n * (p s r * firstCapacity K s r) := fun _ _ => by ring
    have e₂ : ∀ r t', (q r t' : ℝ) * (n * (t * secondCapacity K r t')) =
      t * n * (q r t' * secondCapacity K r t') := fun _ _ => by ring
    have e₃ : ∀ s r, (p s r : ℝ) * (n * (t * ε)) = t * n * (ε * p s r) := fun _ _ => by ring
    have e₄ : ∀ r t', (q r t' : ℝ) * (n * (t * ε)) = t * n * (ε * q r t') := fun _ _ => by ring
    simp only [e₁, e₂, e₃, e₄]
    ring
  have hL : n * natCost d r ≤ log (Fintype.card (Copies X d)) := by
    rw [log_copies]
    unfold natCost cost
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (hx s t) (Nat.cast_nonneg (α := ℝ) (d s t))
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hexp : (ζ - t * log (Fintype.card (Copies X d))) / (1 + t) ≤
      -(n * (t / (1 + t)) * Δ / 2) := by
    rw [div_le_iff₀ h1]
    have e : -(n * (t / (1 + t)) * Δ / 2) * (1 + t) = -(t * (n * (Δ / 2))) := by
      field_simp
    rw [e, hζ]
    have h₃ := mul_le_mul_of_nonneg_left hL ht.le
    have h₄ := mul_le_mul_of_nonneg_left
      (show natCost p (firstCapacity K) + natCost q (secondCapacity K) + ε * N ≤
        natCost d r - Δ / 2 by linarith) (mul_nonneg ht.le hn)
    nlinarith
  set E := m ^ (Fintype.card S * Fintype.card R + Fintype.card R * Fintype.card T +
    Fintype.card S) with hE
  have hE₀ : 0 < E := pow_pos hm _
  have hE₁ : (0 : ℝ) < E := by exact_mod_cast hE₀
  have hfin := hD.trans (hpar.trans (exp_le_exp.mpr hexp))
  have ee : m ^ (Fintype.card S + Fintype.card S * Fintype.card R +
      Fintype.card R * Fintype.card T) = E := by rw [hE]; congr 1; omega
  rw [ee] at hfin
  have hgoal : exp (-(n * (t / (1 + t)) * Δ / 2)) =
      exp (-(n * (t / (1 + t)) * Δ / (2 * E))) ^ E := by
    rw [← exp_nat_mul]
    congr 1
    field_simp
  rw [hgoal] at hfin
  have := (pow_le_pow_iff_left₀ (reliability_nonneg (power_valid n hK) flat_independent C)
    (exp_pos _).le hE₀.ne').mp hfin
  rw [hE] at this
  push_cast at this
  exact this

end TwoStage

#print axioms TwoStage.letter_tilted
#print axioms TwoStage.flat_copies
#print axioms TwoStage.second_decay
