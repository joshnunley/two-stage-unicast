import Endpoint

/-! The least endpoint loss changes by at most the total change in demands and budgets. -/

noncomputable section
open scoped Classical
open Finset Real
namespace TwoStage
variable {S R T : Type} [Fintype S] [Fintype R] [Fintype T]
variable {x x' : S → T → ℝ} {a a' : S → R → ℝ} {b b' : R → T → ℝ}

def change (x y : S → T → ℝ) := ∑ s, ∑ t, |x s t - y s t|

theorem change_nonneg (x y : S → T → ℝ) : 0 ≤ change x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- A bounded price turns a change of budgets into a change of cost. -/
theorem cost_change (d : S → T → ℝ) {k : ℝ} (hd : 0 ≤ d) (hk : ∀ s t, d s t ≤ k)
    (x y : S → T → ℝ) : cost d x ≤ cost d y + k * change x y := by
  unfold cost change
  simp_rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (x s t - y s t)) (hd s t)
  have h₂ := mul_le_mul_of_nonneg_right (hk s t) (abs_nonneg (x s t - y s t))
  rw [mul_sub] at h₁
  linarith

theorem loss_change (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx' : 0 ≤ x') (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    loss x' a' b' ≤ loss x a b + (change x' x + change a a' + change b b') := by
  obtain ⟨hg,⟨P⟩⟩ := (minimum_loss hx ha hb).1
  set g := loss x a b
  set e := change x' x + change a a' + change b b' with he
  have he0 : 0 ≤ e := add_nonneg (add_nonneg (change_nonneg _ _) (change_nonneg _ _))
    (change_nonneg _ _)
  apply loss_le (add_nonneg hg he0)
  have key : Nonempty (Routing x' (incoming a' (g + e)) (outgoing b' (g + e))) := by
    apply route hx'
    intro d p q hd hp hq h
    set u : S → ℝ := fun s => p s none
    set v : T → ℝ := fun t => q none t
    set k := (∑ s, u s) + ∑ t, v t with hk
    have hu : ∀ s, 0 ≤ u s := fun s => hp s none
    have hv : ∀ t, 0 ≤ v t := fun t => hq none t
    have hdk (s : S) (t : T) : d s t ≤ k :=
      (h s none t).trans (add_le_add (single_le_sum (f := u) (fun s _ => hu s) (mem_univ s))
        (single_le_sum (f := v) (fun t _ => hv t) (mem_univ t)))
    have hk0 : 0 ≤ k := add_nonneg (sum_nonneg fun s _ => hu s) (sum_nonneg fun t _ => hv t)
    let p₁ : S → R → ℝ := fun s r => min (p s (some r)) k
    let q₁ : R → T → ℝ := fun r t => min (q (some r) t) k
    have hp₁ : 0 ≤ p₁ := fun s r => le_min (hp s _) hk0
    have hq₁ : 0 ≤ q₁ := fun r t => le_min (hq _ t) hk0
    have ht := P.lift.test d (fun s r => r.elim (u s) (p₁ s)) (fun r t => r.elim (v t) (q₁ · t))
      hd (by intro s r; cases r; exact hu s; exact hp₁ s _)
      (by intro r t; cases r; exact hv t; exact hq₁ _ t) (by
        intro s r t
        cases r with
        | none => exact h s none t
        | some r =>
          have hp₂ : (0 : ℝ) ≤ min (p s (some r)) k := hp₁ s r
          have hq₂ : (0 : ℝ) ≤ min (q (some r) t) k := hq₁ r t
          simp only [Option.elim_some, p₁, q₁]
          rcases min_cases (p s (some r)) k with ⟨e₁,_⟩ | ⟨e₁,_⟩
          · rcases min_cases (q (some r) t) k with ⟨e₂,_⟩ | ⟨e₂,_⟩
            · rw [e₁,e₂]; exact h s (some r) t
            · rw [e₂]; linarith [hdk s t]
          · rw [e₁]; linarith [hdk s t])
    have c₀ := cost_change d hd hdk x' x
    have c₁ := cost_change p₁ hp₁ (fun s r => min_le_right _ _) a a'
    have c₂ := cost_change q₁ hq₁ (fun r t => min_le_right _ _) b b'
    have m₁ : cost p₁ a' ≤ ∑ s, ∑ r, p s (some r) * a' s r :=
      sum_le_sum fun s _ => sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right (min_le_left _ _) (ha' s r)
    have m₂ : cost q₁ b' ≤ ∑ r, ∑ t, q (some r) t * b' r t :=
      sum_le_sum fun r _ => sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hb' r t)
    have e₁ : cost (fun s (r : Option R) => r.elim (u s) (p₁ s)) (incoming a g) +
        cost (fun (r : Option R) t => r.elim (v t) (q₁ · t)) (outgoing b g) =
        cost p₁ a + cost q₁ b + k * g := by
      simp only [cost, Fintype.sum_option, incoming, outgoing, Option.elim_none,
        Option.elim_some, sum_add_distrib, ← sum_mul, hk]
      ring
    have e₂ : cost p (incoming a' (g + e)) + cost q (outgoing b' (g + e)) =
        (∑ s, ∑ r, p s (some r) * a' s r) + (∑ r, ∑ t, q (some r) t * b' r t) + k * (g + e) := by
      simp only [cost, Fintype.sum_option, incoming, outgoing, Option.elim_none,
        Option.elim_some, sum_add_distrib, ← sum_mul, hk, u, v]
      ring
    rw [e₁] at ht
    rw [e₂, he]
    linarith
  obtain ⟨Q⟩ := key
  exact ⟨discard Q⟩

theorem change_comm (x y : S → T → ℝ) : change x y = change y x := by
  simp only [change, abs_sub_comm]

theorem loss_dist (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx' : 0 ≤ x') (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    |loss x a b - loss x' a' b'| ≤ change x x' + change a a' + change b b' := by
  have h₁ := loss_change hx ha hb hx' ha' hb'
  have h₂ := loss_change hx' ha' hb' hx ha hb
  rw [change_comm x' x] at h₁
  rw [change_comm a' a, change_comm b' b] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Smaller demands and larger budgets cannot increase the loss. -/
theorem loss_mono (hx : 0 ≤ x) (h : x ≤ x') (h₁ : a' ≤ a)
    (h₂ : b' ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') : loss x a b ≤ loss x' a' b' := by
  obtain ⟨hg,⟨P⟩⟩ := (minimum_loss (hx.trans h) ha' hb').1
  have := scale_lower (n := 1) (x := x) (a := a) (b := b) one_pos hx (by simpa using h)
    (by simpa using h₁) (by simpa using h₂) hg P
  simpa using this

/-- On the nonnegative orthant the loss is a continuous function of the budgets. -/
theorem continuous_loss (hx : 0 ≤ x) :
    Continuous (fun c : Usage S R T => loss x (c.1 ⊔ 0) (c.2 ⊔ 0)) := by
  rw [continuous_iff_continuousAt]
  intro c
  have hc : Filter.Tendsto (fun z : Usage S R T =>
      change x x + change (z.1 ⊔ 0) (c.1 ⊔ 0) + change (z.2 ⊔ 0) (c.2 ⊔ 0)) (nhds c) (nhds 0) := by
    have hf : Continuous (fun z : Usage S R T =>
        change x x + change (z.1 ⊔ 0) (c.1 ⊔ 0) + change (z.2 ⊔ 0) (c.2 ⊔ 0)) := by
      unfold change
      simp only [Pi.sup_apply, Pi.zero_apply]
      fun_prop
    have h0 := hf.tendsto c
    simpa [change] using h0
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) hc)
  rw [Real.dist_eq]
  exact loss_dist hx le_sup_right le_sup_right hx le_sup_right le_sup_right

end TwoStage

#print axioms TwoStage.cost_change
#print axioms TwoStage.loss_change
#print axioms TwoStage.loss_dist
#print axioms TwoStage.loss_mono
#print axioms TwoStage.continuous_loss
