import Noisy

/-! One use of a routing over noisy links. Each path carries a payload, a link code
    protects the payloads on its link for every label, and a sink guesses the rest. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace TwoStage
open Channel

variable {S R T : Type}
variable {X : S → T → Type} {A Y : S → R → Type} {B Z : R → T → Type}

/-- Link codes for the payloads of all paths through each link. -/
structure LinkCodes (Q : S → T → R → Type) (A Y : S → R → Type) (B Z : R → T → Type) where
  enc : ∀ s r, (∀ t, Q s t r) → A s r
  dec : ∀ s r, Y s r → ∀ t, Q s t r
  enc' : ∀ r t, (∀ s, Q s t r) → B r t
  dec' : ∀ r t, Z r t → ∀ s, Q s t r

/-- Every message is replaced by the payloads of one message with the same payloads,
    which is the message itself on a set given by the embedding e. -/
def LinkCodes.code {Q : S → T → R → Type} (L : LinkCodes Q A Y B Z)
    (e : ∀ s t, (∀ r, Q s t r) → X s t) (e' : ∀ s t, X s t → ∀ r, Q s t r) :
    NoisyCode X A Y B Z where
  send s r x := L.enc s r fun t => e' s t (x t) r
  relay r t y := L.enc' r t fun s => L.dec s r (y s) t
  read t z s := e s t fun r => L.dec' r t (z r) s

variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ s r, Fintype (Y s r)]
variable [∀ r t, Fintype (B r t)] [∀ r t, Fintype (Z r t)]
variable {K : Links A Y B Z} {Q : S → T → R → Type} [∀ s t r, Fintype (Q s t r)]

theorem double_zero {I J : Type} [Fintype I] [Fintype J] {f : I → J → ℝ} {i : I} {j : J}
    (h : f i j = 0) : ∏ i, ∏ j, f i j = 0 :=
  prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) h)

theorem double_nonneg {I J : Type} [Fintype I] [Fintype J] {f : I → J → ℝ}
    (h : ∀ i j, 0 ≤ f i j) : 0 ≤ ∏ i, ∏ j, f i j :=
  prod_nonneg fun i _ => prod_nonneg fun j _ => h i j

theorem double_le {I J : Type} [Fintype I] [Fintype J] {f g : I → J → ℝ}
    (h : ∀ i j, 0 ≤ f i j) (h' : ∀ i j, f i j ≤ g i j) :
    ∏ i, ∏ j, f i j ≤ ∏ i, ∏ j, g i j :=
  prod_le_prod (fun i _ => prod_nonneg fun j _ => h i j) fun i _ =>
    prod_le_prod (fun j _ => h i j) fun j _ => h' i j

omit [(s : S) → (t : T) → Fintype (X s t)] [(s : S) → (r : R) → Fintype (A s r)]
  [(r : R) → (t : T) → Fintype (B r t)] [(s : S) → (t : T) → (r : R) → Fintype (Q s t r)] in
/-- Success of the routed part when the message lies in the set that needs no guess. -/
theorem routed_part (hK : K.Valid) (L : LinkCodes Q A Y B Z)
    {e : ∀ s t, (∀ r, Q s t r) → X s t} {e' : ∀ s t, X s t → ∀ r, Q s t r}
    {f : S → R → ℝ} {g : R → T → ℝ} (hf : ∀ s r, 0 ≤ f s r) (hg : ∀ r t, 0 ≤ g r t)
    (h₁ : ∀ s r m, f s r ≤ ∑ y with L.dec s r y = m, K.first s r (L.enc s r m) y)
    (h₂ : ∀ r t m, g r t ≤ ∑ z with L.dec' r t z = m, K.second r t (L.enc' r t m) z)
    (x : Inputs X) (hx : ∀ s t, e s t (e' s t (x s t)) = x s t) :
    (∏ s, ∏ r, f s r) * ∏ r, ∏ t, g r t ≤
      ∑ y : ∀ s r, Y s r, ∑ z : ∀ r t, Z r t, if (L.code e e').wins (x,y,z) then
        (∏ s, ∏ r, K.first s r ((L.code e e').send s r (x s)) (y s r)) *
          ∏ r, ∏ t, K.second r t ((L.code e e').relay r t fun s => y s r) (z r t) else 0 := by
  set m : ∀ s r, ∀ t, Q s t r := fun s r t => e' s t (x s t) r with hm
  set m' : ∀ r t, ∀ s, Q s t r := fun r t s => e' s t (x s t) r with hm'
  have hpos₁ (s : S) (r : R) (y : Y s r) : (0 : ℝ) ≤
      if L.dec s r y = m s r then K.first s r (L.enc s r (m s r)) y else 0 := by
    split
    · exact (hK.first s r).nonneg _ _
    · exact le_rfl
  have hpos₂ (r : R) (t : T) (z : Z r t) : (0 : ℝ) ≤
      if L.dec' r t z = m' r t then K.second r t (L.enc' r t (m' r t)) z else 0 := by
    split
    · exact (hK.second r t).nonneg _ _
    · exact le_rfl
  calc
    _ ≤ (∏ s, ∏ r, ∑ y, if L.dec s r y = m s r then K.first s r (L.enc s r (m s r)) y else 0) *
        ∏ r, ∏ t, ∑ z, if L.dec' r t z = m' r t then
          K.second r t (L.enc' r t (m' r t)) z else 0 := by
      refine mul_le_mul (double_le hf fun s r => ?_) (double_le hg fun r t => ?_)
        (double_nonneg hg) (double_nonneg fun s r => sum_nonneg fun y _ => hpos₁ s r y)
      · rw [← sum_filter]; exact h₁ s r _
      · rw [← sum_filter]; exact h₂ r t _
    _ = ∑ y : ∀ s r, Y s r, ∑ z : ∀ r t, Z r t,
        (∏ s, ∏ r, if L.dec s r (y s r) = m s r then
          K.first s r (L.enc s r (m s r)) (y s r) else 0) *
        ∏ r, ∏ t, if L.dec' r t (z r t) = m' r t then
          K.second r t (L.enc' r t (m' r t)) (z r t) else 0 := by
      rw [← sum_arrays (fun s r y => if L.dec s r y = m s r then
          K.first s r (L.enc s r (m s r)) y else 0),
        ← sum_arrays (fun r t z => if L.dec' r t z = m' r t then
          K.second r t (L.enc' r t (m' r t)) z else 0), sum_mul_sum]
    _ ≤ _ := by
      refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
      have h0 : (0 : ℝ) ≤ if (L.code e e').wins (x,y,z) then
          (∏ s, ∏ r, K.first s r ((L.code e e').send s r (x s)) (y s r)) *
          ∏ r, ∏ t, K.second r t ((L.code e e').relay r t fun s => y s r) (z r t) else 0 := by
        split
        · exact mul_nonneg (double_nonneg fun s r => (hK.first s r).nonneg _ _)
            (double_nonneg fun r t => (hK.second r t).nonneg _ _)
        · exact le_rfl
      by_cases hy : ∀ s r, L.dec s r (y s r) = m s r
      · by_cases hz : ∀ r t, L.dec' r t (z r t) = m' r t
        · have hw : (L.code e e').wins (x,y,z) := by
            intro t
            funext s
            simp only [LinkCodes.code, hz, hm']
            exact hx s t
          rw [if_pos hw]
          simp only [hy, hz, if_true, LinkCodes.code]
          exact le_rfl
        · push Not at hz
          obtain ⟨r,t,hz⟩ := hz
          rw [double_zero (f := fun r t => if L.dec' r t (z r t) = m' r t then
            K.second r t (L.enc' r t (m' r t)) (z r t) else 0) (if_neg hz), mul_zero]
          exact h0
      · push Not at hy
        obtain ⟨s,r,hy⟩ := hy
        rw [double_zero (f := fun s r => if L.dec s r (y s r) = m s r then
          K.first s r (L.enc s r (m s r)) (y s r) else 0) (if_neg hy), zero_mul]
        exact h0

omit [(s : S) → (r : R) → Fintype (A s r)] [(r : R) → (t : T) → Fintype (B r t)] in
/-- A routed block succeeds with the product of the guessing probabilities and the
    success probabilities of the link codes. -/
theorem routed_success [∀ s t, Nonempty (X s t)] (hK : K.Valid) (L : LinkCodes Q A Y B Z)
    (e : ∀ s t, (∀ r, Q s t r) → X s t) (he : ∀ s t, Function.Injective (e s t))
    [∀ s t r, Nonempty (Q s t r)]
    {f : S → R → ℝ} {g : R → T → ℝ} (hf : ∀ s r, 0 ≤ f s r) (hg : ∀ r t, 0 ≤ g r t)
    (h₁ : ∀ s r m, f s r ≤ ∑ y with L.dec s r y = m, K.first s r (L.enc s r m) y)
    (h₂ : ∀ r t m, g r t ≤ ∑ z with L.dec' r t z = m, K.second r t (L.enc' r t m) z) :
    ∃ C : NoisyCode X A Y B Z,
      (∏ s, ∏ t, (∏ r, (Fintype.card (Q s t r) : ℝ)) / Fintype.card (X s t)) *
        ((∏ s, ∏ r, f s r) * ∏ r, ∏ t, g r t) ≤ noisySuccess K C := by
  let e' : ∀ s t, X s t → ∀ r, Q s t r := fun s t => Function.invFun (e s t)
  have hl (s : S) (t : T) (m : ∀ r, Q s t r) : e' s t (e s t m) = m :=
    Function.leftInverse_invFun (he s t) m
  refine ⟨L.code e e', ?_⟩
  have hflat (s : S) (t : T) (x : X s t) : 0 ≤ flat X s t x := by unfold flat; positivity
  have hcount (s : S) (t : T) : (∏ r, (Fintype.card (Q s t r) : ℝ)) / Fintype.card (X s t) =
      ∑ x : X s t, if e s t (e' s t x) = x then flat X s t x else 0 := by
    rw [← sum_filter]
    simp only [flat]
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    congr 1
    have : ({x : X s t | e s t (e' s t x) = x} : Finset (X s t)) = univ.image (e s t) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨_,h⟩, fun ⟨m,hm⟩ => by rw [← hm, hl]⟩
    rw [this, card_image_of_injective _ (he s t), card_univ, Fintype.card_pi]
    push_cast
    rfl
  have hin (x : Inputs X) : (0 : ℝ) ≤ ∑ y : ∀ s r, Y s r, ∑ z : ∀ r t, Z r t,
      if (L.code e e').wins (x,y,z) then
        (∏ s, ∏ r, K.first s r ((L.code e e').send s r (x s)) (y s r)) *
          ∏ r, ∏ t, K.second r t ((L.code e e').relay r t fun s => y s r) (z r t) else 0 := by
    refine sum_nonneg fun y _ => sum_nonneg fun z _ => ?_
    split
    · exact mul_nonneg (double_nonneg fun s r => (hK.first s r).nonneg _ _)
        (double_nonneg fun r t => (hK.second r t).nonneg _ _)
    · exact le_rfl
  calc
    _ = ∑ x : Inputs X, (∏ s, ∏ t, if e s t (e' s t (x s t)) = x s t then
          flat X s t (x s t) else 0) * ((∏ s, ∏ r, f s r) * ∏ r, ∏ t, g r t) := by
      rw [← sum_mul, sum_arrays (fun s t (x : X s t) => if e s t (e' s t x) = x then
        flat X s t x else 0)]
      simp_rw [hcount]
    _ ≤ ∑ x : Inputs X, (∏ s, ∏ t, flat X s t (x s t)) *
        ∑ y : ∀ s r, Y s r, ∑ z : ∀ r t, Z r t, if (L.code e e').wins (x,y,z) then
        (∏ s, ∏ r, K.first s r ((L.code e e').send s r (x s)) (y s r)) *
          ∏ r, ∏ t, K.second r t ((L.code e e').relay r t fun s => y s r) (z r t) else 0 := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : ∀ s t, e s t (e' s t (x s t)) = x s t
      · simp only [hx, if_true]
        exact mul_le_mul_of_nonneg_left (routed_part hK L hf hg h₁ h₂ x hx)
          (double_nonneg fun s t => hflat s t _)
      · push Not at hx
        obtain ⟨s,t,hx⟩ := hx
        rw [double_zero (f := fun s t => if e s t (e' s t (x s t)) = x s t then
          flat X s t (x s t) else 0) (if_neg hx), zero_mul]
        exact mul_nonneg (double_nonneg fun s t => hflat s t _) (hin x)
    _ = noisySuccess K (L.code e e') := by
      rw [noisySuccess, reliability, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_ite, mul_zero]
      rfl

end TwoStage

#print axioms TwoStage.LinkCodes.code
#print axioms TwoStage.routed_part
#print axioms TwoStage.routed_success
