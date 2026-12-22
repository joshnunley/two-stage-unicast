import Conditioned
import Lipschitz

/-! Blocks of memoryless channels without feedback. The conditioned law gives
    one joint law per link, and the likelihood identity of Section 10. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace TwoStage
open Channel Information

variable {S R T : Type}
variable {X : S → T → Type} {A Y : S → R → Type} {B Z : R → T → Type}
variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ s r, Fintype (Y s r)]
variable [∀ r t, Fintype (B r t)] [∀ r t, Fintype (Z r t)]

abbrev Letters {I J : Type} (n : ℕ) (A : I → J → Type) (i : I) (j : J) := Fin n → A i j

/-- Independent uses of every channel, with the whole input block chosen at once. -/
def Links.power (n : ℕ) (K : Links A Y B Z) :
    Links (Letters n A) (Letters n Y) (Letters n B) (Letters n Z) where
  first s r a y := ∏ i, K.first s r (a i) (y i)
  second r t b z := ∏ i, K.second r t (b i) (z i)

theorem power_channel {A B : Type} [Fintype A] [Fintype B] {W : A → B → ℝ} (n : ℕ)
    (h : IsChannel W) :
    IsChannel (fun (a : Fin n → A) (b : Fin n → B) => ∏ i, W (a i) (b i)) where
  nonneg a b := prod_nonneg fun i _ => h.nonneg _ _
  total a := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) (fun i => W (a i))]
    simp [h.total]

omit [Fintype S] [Fintype R] [Fintype T] in
theorem power_valid {K : Links A Y B Z} (n : ℕ) (h : K.Valid) : (K.power n).Valid where
  first s r := power_channel n (h.first s r)
  second r t := power_channel n (h.second r t)

omit [(s : S) → (r : R) → Fintype (A s r)] [(s : S) → (r : R) → Fintype (Y s r)]
  [(r : R) → (t : T) → Fintype (B r t)] [(r : R) → (t : T) → Fintype (Z r t)] in
theorem power_weight {n : ℕ} {K : Links A Y B Z}
    {C : NoisyCode X (Letters n A) (Letters n Y) (Letters n B) (Letters n Z)}
    {ω : Outcome X (Letters n Y) (Letters n Z)} (h : 0 < weight (K.power n) C (flat X) ω) :
    (∀ s r i, K.first s r (C.send s r (ω.1 s) i) (ω.2.1 s r i) ≠ 0) ∧
    ∀ r t i, K.second r t (C.relay r t (fun s => ω.2.1 s r) i) (ω.2.2 r t i) ≠ 0 := by
  have hw := weight_links _ C h
  refine ⟨fun s r i => ?_, fun r t i => ?_⟩
  · have h₁ : ∏ j, K.first s r (C.send s r (ω.1 s) j) (ω.2.1 s r j) ≠ 0 := hw.1 s r
    exact prod_ne_zero_iff.mp h₁ i (mem_univ i)
  · have h₂ : ∏ j, K.second r t (C.relay r t (fun s => ω.2.1 s r) j) (ω.2.2 r t j) ≠ 0 :=
      hw.2 r t
    exact prod_ne_zero_iff.mp h₂ i (mem_univ i)

/-- One joint input and output law for every link. -/
abbrev LinkLaws (A Y : S → R → Type) (B Z : R → T → Type) :=
  (∀ s r, A s r → Y s r → ℝ) × (∀ r t, B r t → Z r t → ℝ)

/-- Joint laws that use only transitions of positive probability. -/
def Allowed (K : Links A Y B Z) : Set (LinkLaws A Y B Z) :=
  {Q | (∀ s r, IsLaw (Q.1 s r) ∧ Supported (Q.1 s r) (K.first s r)) ∧
    ∀ r t, IsLaw (Q.2 r t) ∧ Supported (Q.2 r t) (K.second r t)}

def divergence (K : Links A Y B Z) (Q : LinkLaws A Y B Z) : ℝ :=
  (∑ s, ∑ r, kl (Q.1 s r) (K.first s r)) + ∑ r, ∑ t, kl (Q.2 r t) (K.second r t)

def firstInfo (Q : LinkLaws A Y B Z) (s : S) (r : R) : ℝ := info (Q.1 s r)
def secondInfo (Q : LinkLaws A Y B Z) (r : R) (t : T) : ℝ := info (Q.2 r t)

/-- Total divergence plus the routing loss at the mutual informations. -/
def objective (K : Links A Y B Z) (r : S → T → ℝ) (Q : LinkLaws A Y B Z) : ℝ :=
  divergence K Q + loss r (firstInfo Q) (secondInfo Q)

variable [∀ s t, Nonempty (X s t)] {n : ℕ} {K : Links A Y B Z}
variable (C : NoisyCode X (Letters n A) (Letters n Y) (Letters n B) (Letters n Z))

/-- The single-letter laws of the links given joint success. -/
def linkLaws (K : Links A Y B Z)
    (C : NoisyCode X (Letters n A) (Letters n Y) (Letters n B) (Letters n Z)) [Law (Recovered (K.power n) C)] : LinkLaws A Y B Z :=
  (fun s r => letters (fun w : Recovered (K.power n) C => C.send s r (w.val.1 s))
      (fun w => w.val.2.1 s r),
    fun r t => letters (fun w : Recovered (K.power n) C => C.relay r t fun s => w.val.2.1 s r)
      (fun w => w.val.2.2 r t))

variable (hK : K.Valid) (hn : 0 < n) (hs : 0 < noisySuccess (K.power n) C)

include hn hs in
theorem linkLaws_allowed :
    let : Law (Recovered (K.power n) C) := recoveredLaw _ C (power_valid n hK) hs
    linkLaws K C ∈ Allowed K := by
  let : Law (Recovered (K.power n) C) := recoveredLaw _ C (power_valid n hK) hs
  refine ⟨fun s r => ⟨letters_law _ _ hn, letters_supported _ _ _ fun w _ =>
      (power_weight w.property.2).1 s r⟩,
    fun r t => ⟨letters_law _ _ hn, letters_supported _ _ _ fun w _ =>
      (power_weight w.property.2).2 r t⟩⟩

include hn hs in
theorem first_allowance :
    let : Law (Recovered (K.power n) C) := recoveredLaw _ C (power_valid n hK) hs
    (noisyDiagram (K.power n) C).First (fun s r => n * noise ((linkLaws K C).1 s r))
      ((n : ℝ) • firstInfo (linkLaws K C)) := by
  let : Law (Recovered (K.power n) C) := recoveredLaw _ C (power_valid n hK) hs
  refine ⟨fun s r => block_noise _ _ hn _ (input_send _ C s r), fun s r => ?_, fun s r => ?_⟩
  · refine (block_out (fun w : Recovered (K.power n) C => C.send s r (w.val.1 s)) _ hn).trans
      (le_of_eq ?_)
    simp only [Pi.smul_apply, smul_eq_mul, firstInfo, info, linkLaws]
    ring
  · exact mul_nonneg (Nat.cast_nonneg n) (info_nonneg (letters_law _ _ hn))

include hn hs in
theorem second_allowance :
    let : Law (Recovered (K.power n) C) := recoveredLaw _ C (power_valid n hK) hs
    (noisyDiagram (K.power n) C).Second (fun r t => n * noise ((linkLaws K C).2 r t))
      ((n : ℝ) • secondInfo (linkLaws K C)) := by
  let : Law (Recovered (K.power n) C) := recoveredLaw _ C (power_valid n hK) hs
  refine ⟨fun r t => block_noise _ _ hn _ (received_relay _ C r t), fun r t => ?_, fun r t => ?_⟩
  · refine (block_out (fun w : Recovered (K.power n) C => C.relay r t fun s => w.val.2.1 s r)
      _ hn).trans (le_of_eq ?_)
    simp only [Pi.smul_apply, smul_eq_mul, secondInfo, info, linkLaws]
    ring
  · exact mul_nonneg (Nat.cast_nonneg n) (info_nonneg (letters_law _ _ hn))

include hn in
/-- The exact relation between success, dependence and divergence. -/
theorem likelihood :
    let : Law (Recovered (K.power n) C) := recoveredLaw _ C (power_valid n hK) hs
    (noisyDiagram (K.power n) C).jointGap (size X)
        (fun s r => n * noise ((linkLaws K C).1 s r))
        (fun r t => n * noise ((linkLaws K C).2 r t)) +
      n * divergence K (linkLaws K C) = -log (noisySuccess (K.power n) C) := by
  let : Law (Recovered (K.power n) C) := recoveredLaw _ C (power_valid n hK) hs
  change _ = -log (noisySuccess (K.power n) C)
  symm
  have h₁ (s : S) (r : R) := block_likelihood
    (fun w : Recovered (K.power n) C => C.send s r (w.val.1 s)) (fun w => w.val.2.1 s r)
    hn (K.first s r) fun w _ => (power_weight w.property.2).1 s r
  have h₂ (r : R) (t : T) := block_likelihood
    (fun w : Recovered (K.power n) C => C.relay r t fun s => w.val.2.1 s r)
    (fun w => w.val.2.2 r t)
    hn (K.second r t) fun w _ => (power_weight w.property.2).2 r t
  have hp (w : Recovered (K.power n) C) : log (Law.prob w) =
      (-(∑ s, ∑ t, size X s t) - log (noisySuccess (K.power n) C)) +
      ((∑ s, ∑ r, log (∏ i, K.first s r (C.send s r (w.val.1 s) i) (w.val.2.1 s r i))) +
        ∑ r, ∑ t, log (∏ i, K.second r t (C.relay r t (fun s => w.val.2.1 s r) i)
          (w.val.2.2 r t i))) := by
    change log (weight (K.power n) C (flat X) w.val / _) = _
    rw [log_div w.property.2.ne' hs.ne', log_weight _ C w.property.2]
    simp only [Links.power]
    ring
  have he := full_info (Ω := Recovered (K.power n) C)
  simp_rw [hp] at he
  rw [mean_add, mean_add, mean_arrays, mean_arrays, ← sum_mul, Law.total, one_mul] at he
  rw [Diagram.jointGap, observes_all, he, divergence]
  have e₁ : ∑ s, ∑ r, ∑ w : Recovered (K.power n) C,
      Law.prob w * log (∏ i, K.first s r (C.send s r (w.val.1 s) i) (w.val.2.1 s r i)) =
      -((∑ s, ∑ r, n * noise ((linkLaws K C).1 s r)) +
        n * ∑ s, ∑ r, kl ((linkLaws K C).1 s r) (K.first s r)) := by
    simp_rw [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => by
      rw [← neg_eq_iff_eq_neg]; exact h₁ s r
  have e₂ : ∑ r, ∑ t, ∑ w : Recovered (K.power n) C,
      Law.prob w * log (∏ i, K.second r t (C.relay r t (fun s => w.val.2.1 s r) i)
        (w.val.2.2 r t i)) =
      -((∑ r, ∑ t, n * noise ((linkLaws K C).2 r t)) +
        n * ∑ r, ∑ t, kl ((linkLaws K C).2 r t) (K.second r t)) := by
    simp_rw [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun r _ => sum_congr rfl fun t _ => by
      rw [← neg_eq_iff_eq_neg]; exact h₂ r t
  rw [e₁, e₂, sum_comm (s := (univ : Finset T))]
  ring

include hK hn hs in
/-- The bound at the laws obtained by conditioning on success. -/
theorem conditioned_bound {r : S → T → ℝ} (hr : 0 ≤ r) (h : (n : ℝ) • r ≤ size X) :
    ∃ Q ∈ Allowed K, noisySuccess (K.power n) C ≤ exp (-(n * objective K r Q)) := by
  let : Law (Recovered (K.power n) C) := recoveredLaw _ C (power_valid n hK) hs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨linkLaws K C, linkLaws_allowed C hK hn hs, ?_⟩
  have hc (s : S) (t : T) : H ((noisyDiagram (K.power n) C).cell s t) ≤ size X s t :=
    log_card fun w : Recovered (K.power n) C => w.val.1 s t
  have ha := first_allowance C hK hn hs
  have hb := second_allowance C hK hn hs
  obtain ⟨P⟩ := (noisyDiagram (K.power n) C).joint_routing hc ha hb
  have hg := ((noisyDiagram (K.power n) C).gap_pos hc ha hb).trans
    ((noisyDiagram (K.power n) C).to_joint _ _ _)
  have hl := scale_lower hn' hr h le_rfl le_rfl hg P
  have hi := likelihood C hK hn hs
  rw [← log_le_iff_le_exp hs, objective]
  linarith

end TwoStage

#print axioms TwoStage.Links.power
#print axioms TwoStage.power_channel
#print axioms TwoStage.power_valid
#print axioms TwoStage.power_weight
#print axioms TwoStage.Allowed
#print axioms TwoStage.linkLaws_allowed
#print axioms TwoStage.first_allowance
#print axioms TwoStage.second_allowance
#print axioms TwoStage.likelihood
#print axioms TwoStage.conditioned_bound
