import Mean
import Noisy
import Seeded

/-! Inequality (10). Integer prices turn a two-stage code over noisy links into a code with
    one sender and one decoder, which uses the links in parallel. -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace TwoStage
open Channel Mean

variable {S R T : Type}
variable {X : S → T → Type} {A Y : S → R → Type} {B Z : R → T → Type}
variable {d : S → T → ℕ} {p : S → R → ℕ} {q : R → T → ℕ}

/-- One sender knows all the data and one decoder sees all the outputs. Link s r is used
    p s r times and link r t is used q r t times, all in parallel. -/
structure ParallelCode (X : S → T → Type) (A Y : S → R → Type) (B Z : R → T → Type)
    (d : S → T → ℕ) (p : S → R → ℕ) (q : R → T → ℕ) where
  first : ∀ s r, Fin (p s r) → Copies X d → A s r
  second : ∀ r t, Fin (q r t) → Copies X d → B r t
  read : Copies Y p → Copies Z q → Copies X d

/-- A channel output is the value of a random function of the input. -/
def network (C : NoisyCode X A Y B Z) :
    Seeded.Network X A Y (fun s r => A s r → Y s r) B Z (fun r t => B r t → Z r t) where
  send := C.send
  first _ _ a u := u a
  relay := C.relay
  second _ _ b v := v b
  read := C.read

/-- Correct decoding for given rows and random functions. -/
def Works (C : NoisyCode X A Y B Z) (x : Inputs X) (u : ∀ e : S × R, A e.1 e.2 → Y e.1 e.2)
    (v : ∀ e : R × T, B e.1 e.2 → Z e.1 e.2) : Prop :=
  ∀ t, C.read t (fun r => v (r,t) (C.relay r t fun s => u (s,r) (C.send s r (x s)))) =
    fun s => x s t

variable {m : ℕ}
abbrev RowTable (X : S → T → Type) (m : ℕ) := ∀ e : S × T, Fin m → X e.1 e.2
abbrev SeedTable (A Y : S → R → Type) (m : ℕ) := ∀ e : S × R, Fin m → A e.1 e.2 → Y e.1 e.2

/-- Every choice from the lists decodes correctly. -/
def GoodTable (C : NoisyCode X A Y B Z) (x : RowTable X m) (u : SeedTable A Y m)
    (v : SeedTable B Z m) : Prop :=
  ∀ (k : S → Fin m) (k₁ : S × R → Fin m) (k₂ : R × T → Fin m),
    Works C (fun s t => x (s,t) (k s)) (fun e => u e (k₁ e)) fun e => v e (k₂ e)

def clip (hm : 0 < m) (n : ℕ) : Fin m := ⟨min n (m-1), by omega⟩

/-- The rows of a table, with the last row repeated. -/
def tableRows (hm : 0 < m) (x : RowTable X m) : Samples X := fun s n t => x (s,t) (clip hm n)

/-- Put the data at the beginning of the lists. -/
def fill (x : RowTable X m) (w : Copies X d) : RowTable X m :=
  put (fun e : S × T => d e.1 e.2) x fun e => w e.1 e.2

/-- The code obtained from given shared lists. The decoder uses only their last entries. -/
def parallel (C : NoisyCode X A Y B Z) (h : Prices d p q) (hm : 0 < m) (x : RowTable X m)
    (u : SeedTable A Y m) (v : SeedTable B Z m) : ParallelCode X A Y B Z d p q where
  first s r i w := C.send s r (tableRows hm (fill x w) s i)
  second r t j w := C.relay r t fun s => u (s,r) (clip hm (m-1))
    (C.send s r (tableRows hm (fill x w) s (Seeded.rows d (m-1) t j s)))
  read y z s t i := C.read t (Seeded.reproduce (network C) d p q h
    (fun s t => x (s,t) (clip hm (m-1))) (fun s r => u (s,r) (clip hm (m-1)))
    (fun r t => v (r,t) (clip hm (m-1))) y z t (d s t - 1 - i)) s

/-- On a good table the parallel code recovers all of its data. -/
theorem parallel_correct (C : NoisyCode X A Y B Z) (h : Prices d p q) (hm : 0 < m)
    (hd : ∀ s t, d s t < m) (hp : ∀ s r, p s r < m) (hq : ∀ r t, q r t < m)
    (x : RowTable X m) (u : SeedTable A Y m) (v : SeedTable B Z m) (w : Copies X d)
    (u' : ∀ e : S × R, Fin (p e.1 e.2) → A e.1 e.2 → Y e.1 e.2)
    (v' : ∀ e : R × T, Fin (q e.1 e.2) → B e.1 e.2 → Z e.1 e.2)
    (good : GoodTable C (fill x w) (put (fun e : S × R => p e.1 e.2) u u')
      (put (fun e : R × T => q e.1 e.2) v v')) :
    let D := parallel C h hm x u v
    D.read (fun s r i => u' (s,r) i (D.first s r i w))
      (fun r t j => v' (r,t) j (D.second r t j w)) = w := by
  intro D
  let x' := fill x w
  let u₁ := put (fun e : S × R => p e.1 e.2) u u'
  let v₁ := put (fun e : R × T => q e.1 e.2) v v'
  let U : ∀ s r, ℕ → A s r → Y s r := fun s r n => u₁ (s,r) (clip hm n)
  let V : ∀ r t, ℕ → B r t → Z r t := fun r t n => v₁ (r,t) (clip hm n)
  have hg : Seeded.Good (network C) (tableRows hm x') U V (m-1) := by
    intro i k l _ _ _ t s
    exact congrFun (good (fun s => clip hm (i s)) (fun e => clip hm (k e.1 e.2))
      (fun e => clip hm (l e.1 e.2)) t) s
  have hlast : (clip hm (m-1)).val = m - 1 := min_self _
  have hx : (fun s => tableRows hm x' s (m-1)) = fun s t => x (s,t) (clip hm (m-1)) := by
    funext s t
    have := hd s t
    simp only [tableRows, x', fill, put]
    rw [dif_neg (by rw [hlast]; omega)]
  have hu (s : S) (r : R) : U s r (m-1) = u (s,r) (clip hm (m-1)) := by
    have := hp s r
    simp only [U, u₁, put]
    rw [dif_neg (by rw [hlast]; omega)]
  have hv (r : R) (t : T) : V r t (m-1) = v (r,t) (clip hm (m-1)) := by
    have := hq r t
    simp only [V, v₁, put]
    rw [dif_neg (by rw [hlast]; omega)]
  have hy : (fun s r i => u' (s,r) i (D.first s r i w)) =
      Seeded.firstRecord (network C) (tableRows hm x') U p := by
    funext s r i
    have := hp s r
    have hi' : i.val < p s r := i.isLt
    have hi : (clip hm i.val).val = i.val := min_eq_left (by omega)
    simp only [Seeded.firstRecord, network, U, u₁, put, hi]
    rw [dif_pos i.isLt]
    rfl
  have hz : (fun r t j => v' (r,t) j (D.second r t j w)) =
      Seeded.secondRecord (network C) (tableRows hm x') U V d q (m-1) := by
    funext r t j
    have := hq r t
    have hj' : j.val < q r t := j.isLt
    have hj : (clip hm j.val).val = j.val := min_eq_left (by omega)
    simp only [Seeded.secondRecord, network, hu]
    simp only [V, v₁, put, hj]
    rw [dif_pos j.isLt]
    rfl
  funext s t i
  have hr := Seeded.recover (network C) (tableRows hm x') U V d p q (m-1) h
    (fun s t => by have := hd s t; omega) (fun r t => by have := hq r t; omega) hg s t i
  rw [hy, hz]
  have hw : tableRows hm x' s i.val t = w s t i := by
    have := hd s t
    have hi : (clip hm i.val).val = i.val := min_eq_left (by omega)
    simp only [tableRows, x', fill, put, hi]
    rw [dif_pos i.isLt]
  rw [← hw, ← hr]
  unfold Seeded.replay
  simp only [hx, hu, hv]
  rfl

section sums
variable {I J : Type} [Fintype I] [Fintype J]

/-- Arrays indexed by pairs. -/
def pairs (F : I → J → Type) : (∀ e : I × J, F e.1 e.2) ≃ ∀ i j, F i j :=
  ⟨fun f i j => f (i,j), fun g e => g e.1 e.2, fun _ => rfl, fun _ => rfl⟩

theorem pairs_mean {D G : I → J → Type} [∀ i j, Fintype (D i j)] [∀ i j, Fintype (G i j)]
    {w : ∀ i j, D i j → ℝ} {φ : ∀ i j, D i j → G i j} {v : ∀ i j, G i j → ℝ}
    (h : ∀ i j, Pushes (w i j) (φ i j) (v i j)) (F : (∀ i j, G i j) → ℝ) :
    ∑ u : ∀ e : I × J, D e.1 e.2, (∏ e, w e.1 e.2 (u e)) * F (fun i j => φ i j (u (i,j))) =
      ∑ y : ∀ i j, G i j, (∏ i, ∏ j, v i j (y i j)) * F y := by
  have := (Pushes.pi (I := I × J) (w := fun e => w e.1 e.2) (φ := fun e => φ e.1 e.2)
    (v := fun e => v e.1 e.2) fun e => h e.1 e.2).mean fun y => F fun i j => y (i,j)
  rw [this]
  refine Fintype.sum_equiv (pairs G) _ _ fun y => ?_
  rw [Fintype.prod_prod_type]
  rfl

theorem exists_large {A : Type} [Fintype A] {w : A → ℝ} (hw : IsProb w) {f : A → ℝ} {c : ℝ}
    (h : c ≤ ∑ x, w x * f x) : ∃ x, c ≤ f x := by
  by_contra! hf
  have h₁ : ∑ x, w x * f x ≤ ∑ x, w x * c :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x).le (hw.nonneg x)
  rw [← sum_mul, hw.total, one_mul] at h₁
  have h₂ := le_antisymm h₁ h
  have h₃ : ∀ x, w x = 0 := by
    intro x
    have := (sum_eq_sum_iff_of_le fun x (_ : x ∈ univ) =>
      mul_le_mul_of_nonneg_left (hf x).le (hw.nonneg x)).mp
        (by rw [h₂, ← sum_mul, hw.total, one_mul]) x (mem_univ x)
    by_contra hx
    exact (hf x).ne (mul_left_cancel₀ hx this)
  have := hw.total
  simp [h₃] at this

end sums

section main
variable [Fintype S] [Fintype R] [Fintype T]
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ s r, Fintype (Y s r)]
variable [∀ r t, Fintype (B r t)] [∀ r t, Fintype (Z r t)]
variable {K : Links A Y B Z} {μ : ∀ s t, X s t → ℝ}

/-- Probability that the decoder recovers all copies of independent data. -/
def parallelSuccess (K : Links A Y B Z) (μ : ∀ s t, X s t → ℝ)
    (D : ParallelCode X A Y B Z d p q) : ℝ :=
  ∑ w : Copies X d, (∏ s, ∏ t, ∏ i, μ s t (w s t i)) *
    ∑ y : Copies Y p, (∏ s, ∏ r, ∏ i, K.first s r (D.first s r i w) (y s r i)) *
      ∑ z : Copies Z q, (∏ r, ∏ t, ∏ j, K.second r t (D.second r t j w) (z r t j)) *
        flag (D.read y z = w)

/-- Law of the random functions for one link. -/
def seedLaw {I J : Type} {A Y : I → J → Type} [∀ i j, Fintype (A i j)]
    (W : ∀ i j, A i j → Y i j → ℝ) (e : I × J) (u : A e.1 e.2 → Y e.1 e.2) : ℝ :=
  ∏ a, W e.1 e.2 a (u a)

theorem seedLaw_prob {I J : Type} {A Y : I → J → Type} [∀ i j, Fintype (A i j)]
    [∀ i j, Fintype (Y i j)] {W : ∀ i j, A i j → Y i j → ℝ} (h : ∀ i j, IsChannel (W i j))
    (e : I × J) : IsProb (seedLaw W e) :=
  prob_pi fun a => ⟨(h e.1 e.2).nonneg a,(h e.1 e.2).total a⟩

theorem channel_prob {A B : Type} [Fintype A] [Fintype B] {W : A → B → ℝ} (h : IsChannel W)
    (a : A) : IsProb (W a) := ⟨h.nonneg a,h.total a⟩

/-- The success probability in terms of random functions. -/
theorem reliability_seeds (hK : K.Valid) (C : NoisyCode X A Y B Z) :
    reliability K C μ = ∑ x : Inputs X, (∏ s, ∏ t, μ s t (x s t)) *
      ∑ u : ∀ e : S × R, A e.1 e.2 → Y e.1 e.2, (∏ e, seedLaw K.first e (u e)) *
        ∑ v : ∀ e : R × T, B e.1 e.2 → Z e.1 e.2, (∏ e, seedLaw K.second e (v e)) *
          flag (Works C x u v) := by
  rw [reliability, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  have h₂ (y : ∀ s r, Y s r) := pairs_mean
    (fun r t => seed (fun b => channel_prob (hK.second r t) b) (C.relay r t fun s => y s r))
    fun z => flag (∀ t, C.read t (fun r => z r t) = fun s => x s t)
  have h₁ := pairs_mean
    (fun s r => seed (fun a => channel_prob (hK.first s r) a) (C.send s r (x s)))
    fun y => ∑ z : ∀ r t, Z r t, (∏ r, ∏ t, K.second r t (C.relay r t fun s => y s r) (z r t)) *
      flag (∀ t, C.read t (fun r => z r t) = fun s => x s t)
  have h₃ : ∑ u : ∀ e : S × R, A e.1 e.2 → Y e.1 e.2, (∏ e, seedLaw K.first e (u e)) *
        ∑ v : ∀ e : R × T, B e.1 e.2 → Z e.1 e.2, (∏ e, seedLaw K.second e (v e)) *
          flag (Works C x u v) =
      ∑ y : ∀ s r, Y s r, (∏ s, ∏ r, K.first s r (C.send s r (x s)) (y s r)) *
        ∑ z : ∀ r t, Z r t, (∏ r, ∏ t, K.second r t (C.relay r t fun s => y s r) (z r t)) *
          flag (∀ t, C.read t (fun r => z r t) = fun s => x s t) := by
    refine Eq.trans (sum_congr rfl fun u _ => ?_) h₁
    congr 1
    exact h₂ fun s r => u (s,r) (C.send s r (x s))
  rw [h₃, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  unfold flag
  by_cases hw : C.wins (x,y,z)
  · rw [if_pos hw, if_pos (c := ∀ t, C.read t (fun r => z r t) = fun s => x s t) hw]
    simp only [weight]
    ring
  · rw [if_neg hw, if_neg (c := ∀ t, C.read t (fun r => z r t) = fun s => x s t) hw]
    ring

section order
variable {D₁ D₂ D₃ : Type} [Fintype D₁] [Fintype D₂] [Fintype D₃]
variable (f : D₁ → ℝ) (g : D₂ → ℝ) (h : D₃ → ℝ) (F : D₁ → D₂ → D₃ → ℝ)

theorem last_first : ∑ a, f a * ∑ b, g b * ∑ c, h c * F a b c =
    ∑ θ : D₂ × D₃, (g θ.1 * h θ.2) * ∑ a, f a * F a θ.1 θ.2 := by
  simp_rw [Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by ring

theorem last_second : ∑ a, f a * ∑ b, g b * ∑ c, h c * F a b c =
    ∑ θ : D₁ × D₃, (f θ.1 * h θ.2) * ∑ b, g b * F θ.1 b θ.2 := by
  simp_rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by ring

theorem last_third : ∑ a, f a * ∑ b, g b * ∑ c, h c * F a b c =
    ∑ θ : D₁ × D₂, (f θ.1 * g θ.2) * ∑ c, h c * F θ.1 θ.2 c := by
  simp_rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

theorem prob_pair {f : D₁ → ℝ} {g : D₂ → ℝ} (hf : IsProb f) (hg : IsProb g) :
    IsProb fun θ : D₁ × D₂ => f θ.1 * g θ.2 where
  nonneg θ := mul_nonneg (hf.nonneg _) (hg.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, hg.total, mul_one, hf.total]

end order

/-- Independent lists of m rows for each source and m random functions for each link are
    good with probability at least the stated power of the success probability. -/
theorem good_probability (hK : K.Valid) (hμ : Independent μ) (C : NoisyCode X A Y B Z) (m : ℕ) :
    reliability K C μ ^ (m ^ (Fintype.card S + Fintype.card S * Fintype.card R +
        Fintype.card R * Fintype.card T)) ≤
      ∑ x : RowTable X m, (∏ e, ∏ k, μ e.1 e.2 (x e k)) *
        ∑ u : SeedTable A Y m, (∏ e, ∏ k, seedLaw K.first e (u e k)) *
          ∑ v : SeedTable B Z m, (∏ e, ∏ k, seedLaw K.second e (v e k)) *
            flag (GoodTable C x u v) := by
  have hx : ∀ s, IsProb fun x : ∀ t, X s t => ∏ t, μ s t (x t) := fun s =>
    prob_pi fun t => ⟨hμ.nonneg _ _,hμ.total _ _⟩
  have hu : ∀ e : S × R, IsProb (seedLaw K.first e) := seedLaw_prob hK.first
  have hv : ∀ e : R × T, IsProb (seedLaw K.second e) := seedLaw_prob hK.second
  have hxl : IsProb fun x : ∀ s, Fin m → ∀ t, X s t => ∏ s, ∏ k, ∏ t, μ s t (x s k t) :=
    prob_pi (lists_prob hx)
  have hul : IsProb fun u : SeedTable A Y m => ∏ e, ∏ k, seedLaw K.first e (u e k) :=
    prob_pi (lists_prob hu)
  -- lists of rows
  have h₁ := density_with (prob_pair (prob_pi hu) (prob_pi hv)) hx
    (fun θ x => Works C x θ.1 θ.2) m
  rw [← last_first (fun x : Inputs X => ∏ s, ∏ t, μ s t (x s t))
      (fun u : ∀ e : S × R, A e.1 e.2 → Y e.1 e.2 => ∏ e, seedLaw K.first e (u e))
      (fun v : ∀ e : R × T, B e.1 e.2 → Z e.1 e.2 => ∏ e, seedLaw K.second e (v e))
      (fun x u v => flag (Works C x u v)), ← reliability_seeds hK C,
    ← last_first (fun x : ∀ s, Fin m → ∀ t, X s t => ∏ s, ∏ k, ∏ t, μ s t (x s k t))
      (fun u : ∀ e : S × R, A e.1 e.2 → Y e.1 e.2 => ∏ e, seedLaw K.first e (u e))
      (fun v : ∀ e : R × T, B e.1 e.2 → Z e.1 e.2 => ∏ e, seedLaw K.second e (v e))
      (fun x u v => flag (∀ k : S → Fin m, Works C (fun s => x s (k s)) u v))] at h₁
  -- lists of random functions for the first links
  have h₂ := density_with (prob_pair hxl (prob_pi hv)) hu
    (fun θ u => ∀ k : S → Fin m, Works C (fun s => θ.1 s (k s)) u θ.2) m
  rw [← last_second (fun x : ∀ s, Fin m → ∀ t, X s t => ∏ s, ∏ k, ∏ t, μ s t (x s k t))
      (fun u : ∀ e : S × R, A e.1 e.2 → Y e.1 e.2 => ∏ e, seedLaw K.first e (u e))
      (fun v : ∀ e : R × T, B e.1 e.2 → Z e.1 e.2 => ∏ e, seedLaw K.second e (v e))
      (fun x u v => flag (∀ k : S → Fin m, Works C (fun s => x s (k s)) u v)),
    ← last_second (fun x : ∀ s, Fin m → ∀ t, X s t => ∏ s, ∏ k, ∏ t, μ s t (x s k t))
      (fun u : SeedTable A Y m => ∏ e, ∏ k, seedLaw K.first e (u e k))
      (fun v : ∀ e : R × T, B e.1 e.2 → Z e.1 e.2 => ∏ e, seedLaw K.second e (v e))
      (fun x u v => flag (∀ (k₁ : S × R → Fin m) (k : S → Fin m),
      Works C (fun s => x s (k s)) (fun e => u e (k₁ e)) v))] at h₂
  -- lists of random functions for the second links
  have h₃ := density_with (prob_pair hxl hul) hv
    (fun θ v => ∀ (k₁ : S × R → Fin m) (k : S → Fin m),
      Works C (fun s => θ.1 s (k s)) (fun e => θ.2 e (k₁ e)) v) m
  rw [← last_third (fun x : ∀ s, Fin m → ∀ t, X s t => ∏ s, ∏ k, ∏ t, μ s t (x s k t))
      (fun u : SeedTable A Y m => ∏ e, ∏ k, seedLaw K.first e (u e k))
      (fun v : ∀ e : R × T, B e.1 e.2 → Z e.1 e.2 => ∏ e, seedLaw K.second e (v e))
      (fun x u v => flag (∀ (k₁ : S × R → Fin m) (k : S → Fin m),
      Works C (fun s => x s (k s)) (fun e => u e (k₁ e)) v)),
    ← last_third (fun x : ∀ s, Fin m → ∀ t, X s t => ∏ s, ∏ k, ∏ t, μ s t (x s k t))
      (fun u : SeedTable A Y m => ∏ e, ∏ k, seedLaw K.first e (u e k))
      (fun v : SeedTable B Z m => ∏ e, ∏ k, seedLaw K.second e (v e k))
      (fun x u v => flag (∀ (k₂ : R × T → Fin m) (k₁ : S × R → Fin m) (k : S → Fin m),
      Works C (fun s => x s (k s)) (fun e => u e (k₁ e)) fun e => v e (k₂ e)))] at h₃
  have hρ := reliability_nonneg hK hμ C
  rw [pow_add, pow_add, pow_mul, pow_mul, ← Fintype.card_prod, ← Fintype.card_prod]
  refine (pow_le_pow_left₀ (pow_nonneg (pow_nonneg hρ _) _)
    ((pow_le_pow_left₀ (pow_nonneg hρ _) h₁ _).trans h₂) _).trans (h₃.trans (le_of_eq ?_))
  let turn : (∀ s, Fin m → ∀ t, X s t) ≃ RowTable X m :=
    ⟨fun f e k => f e.1 k e.2, fun g s k t => g (s,t) k, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv turn _ _ fun x => ?_
  have hw : ∏ s, ∏ k, ∏ t, μ s t (x s k t) = ∏ e : S × T, ∏ k, μ e.1 e.2 (turn x e k) := by
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun s _ => prod_comm
  rw [hw]
  congr 1
  refine sum_congr rfl fun u _ => congrArg _ (sum_congr rfl fun v _ => congrArg _ ?_)
  refine congrArg flag (propext ⟨fun h k k₁ k₂ => h k₂ k₁ k, fun h k₂ k₁ k => h k k₁ k₂⟩)

/-- Inequality (10). A code of joint success ρ gives a parallel code for d s t copies of
    each message with success at least ρ to the power m ^ (|S| + number of links), where m
    exceeds every price. -/
theorem parallel_code (hK : K.Valid) (hμ : Independent μ) (C : NoisyCode X A Y B Z)
    (h : Prices d p q) (hm : 0 < m) (hd : ∀ s t, d s t < m) (hp : ∀ s r, p s r < m)
    (hq : ∀ r t, q r t < m) :
    ∃ D : ParallelCode X A Y B Z d p q,
      reliability K C μ ^ (m ^ (Fintype.card S + Fintype.card S * Fintype.card R +
        Fintype.card R * Fintype.card T)) ≤ parallelSuccess K μ D := by
  have hx : ∀ e : S × T, IsProb (μ e.1 e.2) := fun e => ⟨hμ.nonneg _ _,hμ.total _ _⟩
  have hu : ∀ e : S × R, IsProb (seedLaw K.first e) := seedLaw_prob hK.first
  have hv : ∀ e : R × T, IsProb (seedLaw K.second e) := seedLaw_prob hK.second
  have pw : IsProb fun w : ∀ e : S × T, Fin (d e.1 e.2) → X e.1 e.2 =>
      ∏ e, ∏ i, μ e.1 e.2 (w e i) := prob_pi fun e => lists_prob hx e
  have pu' : IsProb fun u : ∀ e : S × R, Fin (p e.1 e.2) → A e.1 e.2 → Y e.1 e.2 =>
      ∏ e, ∏ i, seedLaw K.first e (u e i) := prob_pi fun e => lists_prob hu e
  have pv' : IsProb fun v : ∀ e : R × T, Fin (q e.1 e.2) → B e.1 e.2 → Z e.1 e.2 =>
      ∏ e, ∏ i, seedLaw K.second e (v e i) := prob_pi fun e => lists_prob hv e
  have hgood := good_probability (m := m) hK hμ C
  set c := reliability K C μ ^ (m ^ (Fintype.card S + Fintype.card S * Fintype.card R +
        Fintype.card R * Fintype.card T))
  -- fix the shared rows, then the shared seeds of the first links, then of the second links
  rw [← refill hx (d := fun e : S × T => d e.1 e.2) (fun e => (hd _ _).le)] at hgood
  obtain ⟨x,hx'⟩ := exists_large (prob_pi fun e => lists_prob hx e) hgood
  have e₁ (w : ∀ e : S × T, Fin (d e.1 e.2) → X e.1 e.2) := refill hu
    (d := fun e : S × R => p e.1 e.2) (m := m) (fun e => (hp _ _).le) fun u =>
      ∑ v : SeedTable B Z m, (∏ e, ∏ k, seedLaw K.second e (v e k)) *
        flag (GoodTable C (put (fun e : S × T => d e.1 e.2) x w) u v)
  simp_rw [← e₁] at hx'
  have hx₂ : c ≤ ∑ u : SeedTable A Y m, (∏ e, ∏ k, seedLaw K.first e (u e k)) *
      ∑ w : ∀ e : S × T, Fin (d e.1 e.2) → X e.1 e.2, (∏ e, ∏ i, μ e.1 e.2 (w e i)) *
        ∑ u' : ∀ e : S × R, Fin (p e.1 e.2) → A e.1 e.2 → Y e.1 e.2,
          (∏ e, ∏ i, seedLaw K.first e (u' e i)) *
          ∑ v : SeedTable B Z m, (∏ e, ∏ k, seedLaw K.second e (v e k)) *
            flag (GoodTable C (put (fun e : S × T => d e.1 e.2) x w)
              (put (fun e : S × R => p e.1 e.2) u u') v) := by
    refine hx'.trans (le_of_eq ?_)
    simp_rw [mul_sum (s := (univ : Finset (SeedTable A Y m))),
      mul_sum (s := (univ : Finset (∀ e : S × T, Fin (d e.1 e.2) → X e.1 e.2)))]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => mul_left_comm _ _ _
  obtain ⟨u,hu'⟩ := exists_large (prob_pi fun e => lists_prob hu e) hx₂
  have e₂ (w : ∀ e : S × T, Fin (d e.1 e.2) → X e.1 e.2)
      (u' : ∀ e : S × R, Fin (p e.1 e.2) → A e.1 e.2 → Y e.1 e.2) := refill hv
    (d := fun e : R × T => q e.1 e.2) (m := m) (fun e => (hq _ _).le) fun v =>
        flag (GoodTable C (put (fun e : S × T => d e.1 e.2) x w)
          (put (fun e : S × R => p e.1 e.2) u u') v)
  simp_rw [← e₂] at hu'
  have hu₂ : c ≤ ∑ v : SeedTable B Z m, (∏ e, ∏ k, seedLaw K.second e (v e k)) *
      ∑ w : ∀ e : S × T, Fin (d e.1 e.2) → X e.1 e.2, (∏ e, ∏ i, μ e.1 e.2 (w e i)) *
        ∑ u' : ∀ e : S × R, Fin (p e.1 e.2) → A e.1 e.2 → Y e.1 e.2,
          (∏ e, ∏ i, seedLaw K.first e (u' e i)) *
          ∑ v' : ∀ e : R × T, Fin (q e.1 e.2) → B e.1 e.2 → Z e.1 e.2,
            (∏ e, ∏ i, seedLaw K.second e (v' e i)) *
            flag (GoodTable C (put (fun e : S × T => d e.1 e.2) x w)
              (put (fun e : S × R => p e.1 e.2) u u')
              (put (fun e : R × T => q e.1 e.2) v v')) := by
    refine hu'.trans (le_of_eq ?_)
    simp_rw [mul_sum (s := (univ : Finset (SeedTable B Z m))),
      mul_sum (s := (univ : Finset (∀ e : S × T, Fin (d e.1 e.2) → X e.1 e.2)))]
    rw [sum_comm (s := (univ : Finset (SeedTable B Z m)))]
    refine sum_congr rfl fun w _ => ?_
    simp_rw [mul_sum (s := (univ : Finset (∀ e : S × R, Fin (p e.1 e.2) → A e.1 e.2 → Y e.1 e.2)))]
    rw [sum_comm (s := (univ : Finset (SeedTable B Z m)))]
    refine sum_congr rfl fun u' _ => ?_
    simp_rw [mul_sum (s := (univ : Finset (SeedTable B Z m)))]
    refine sum_congr rfl fun v _ => ?_
    ring
  obtain ⟨v,hv'⟩ := exists_large (prob_pi fun e => lists_prob hv e) hu₂
  let D := parallel C h hm x u v
  refine ⟨D, hv'.trans ?_⟩
  -- a good table decodes, so the outputs of the actual channels decode
  have hle (w : ∀ e : S × T, Fin (d e.1 e.2) → X e.1 e.2)
      (u' : ∀ e : S × R, Fin (p e.1 e.2) → A e.1 e.2 → Y e.1 e.2)
      (v' : ∀ e : R × T, Fin (q e.1 e.2) → B e.1 e.2 → Z e.1 e.2) :
      flag (GoodTable C (put (fun e : S × T => d e.1 e.2) x w)
          (put (fun e : S × R => p e.1 e.2) u u') (put (fun e : R × T => q e.1 e.2) v v')) ≤
        flag (D.read (fun s r i => u' (s,r) i (D.first s r i fun s t => w (s,t)))
          (fun r t j => v' (r,t) j (D.second r t j fun s t => w (s,t))) = fun s t => w (s,t)) := by
    unfold flag
    split
    · rename_i hg
      rw [if_pos (parallel_correct C h hm hd hp hq x u v (fun s t => w (s,t)) u' v' hg)]
    · split <;> norm_num
  have hrun (w : Copies X d) :
      ∑ u' : ∀ e : S × R, Fin (p e.1 e.2) → A e.1 e.2 → Y e.1 e.2,
          (∏ e, ∏ i, seedLaw K.first e (u' e i)) *
        ∑ v' : ∀ e : R × T, Fin (q e.1 e.2) → B e.1 e.2 → Z e.1 e.2,
          (∏ e, ∏ i, seedLaw K.second e (v' e i)) *
          flag (D.read (fun s r i => u' (s,r) i (D.first s r i w))
            (fun r t j => v' (r,t) j (D.second r t j w)) = w) =
      ∑ y : Copies Y p, (∏ s, ∏ r, ∏ i, K.first s r (D.first s r i w) (y s r i)) *
        ∑ z : Copies Z q, (∏ r, ∏ t, ∏ j, K.second r t (D.second r t j w) (z r t j)) *
          flag (D.read y z = w) := by
    have h₂ (y : Copies Y p) := pairs_mean
      (fun r t => Pushes.pi fun j : Fin (q r t) =>
        seed (fun b => channel_prob (hK.second r t) b) (D.second r t j w))
      fun z : Copies Z q => flag (D.read y z = w)
    have h₁ := pairs_mean
      (fun s r => Pushes.pi fun i : Fin (p s r) =>
        seed (fun a => channel_prob (hK.first s r) a) (D.first s r i w))
      fun y : Copies Y p =>
        ∑ z : Copies Z q, (∏ r, ∏ t, ∏ j, K.second r t (D.second r t j w) (z r t j)) *
          flag (D.read y z = w)
    refine Eq.trans (sum_congr rfl fun u' _ => ?_) h₁
    congr 1
    exact h₂ fun s r i => u' (s,r) i (D.first s r i w)
  calc
    _ ≤ ∑ w : ∀ e : S × T, Fin (d e.1 e.2) → X e.1 e.2, (∏ e, ∏ i, μ e.1 e.2 (w e i)) *
        ∑ u' : ∀ e : S × R, Fin (p e.1 e.2) → A e.1 e.2 → Y e.1 e.2,
          (∏ e, ∏ i, seedLaw K.first e (u' e i)) *
        ∑ v' : ∀ e : R × T, Fin (q e.1 e.2) → B e.1 e.2 → Z e.1 e.2,
          (∏ e, ∏ i, seedLaw K.second e (v' e i)) *
          flag (D.read (fun s r i => u' (s,r) i (D.first s r i fun s t => w (s,t)))
            (fun r t j => v' (r,t) j (D.second r t j fun s t => w (s,t))) =
              fun s t => w (s,t)) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (sum_le_sum fun u' _ =>
        mul_le_mul_of_nonneg_left (sum_le_sum fun v' _ =>
          mul_le_mul_of_nonneg_left (hle w u' v') (pv'.nonneg v')) (pu'.nonneg u')) (pw.nonneg w)
    _ = parallelSuccess K μ D := by
      unfold parallelSuccess
      refine Fintype.sum_equiv (pairs fun s t => Fin (d s t) → X s t) _ _ fun w => ?_
      rw [← hrun, Fintype.prod_prod_type]
      rfl

end main
end TwoStage

#print axioms TwoStage.parallel
#print axioms TwoStage.parallel_correct
#print axioms TwoStage.pairs_mean
#print axioms TwoStage.exists_large
#print axioms TwoStage.reliability_seeds
#print axioms TwoStage.last_first
#print axioms TwoStage.last_second
#print axioms TwoStage.last_third
#print axioms TwoStage.good_probability
#print axioms TwoStage.parallel_code
