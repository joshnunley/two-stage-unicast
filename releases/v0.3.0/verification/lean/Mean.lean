import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Products of arbitrary finite laws. The inequality for lists of independent
    samples holds for these laws, and not just for uniform ones. -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Mean

/-- A probability law on a finite type. -/
structure IsProb {A : Type} [Fintype A] (w : A → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

section products
variable {I : Type} [Fintype I] [DecidableEq I] {Y : I → Type} [∀ i, Fintype (Y i)]
variable {w : ∀ i, Y i → ℝ}

theorem prob_pi (h : ∀ i, IsProb (w i)) : IsProb fun x : ∀ i, Y i => ∏ i, w i (x i) where
  nonneg x := prod_nonneg fun i _ => (h i).nonneg _
  total := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) w]
    simp [fun i => (h i).total]

/-- Resampling one coordinate does not change a mean. -/
theorem resample (h : ∀ i, IsProb (w i)) (s : I) (f : (∀ i, Y i) → ℝ) :
    ∑ x : ∀ i, Y i, (∏ i, w i (x i)) * ∑ y, w s y * f (Function.update x s y) =
      ∑ x : ∀ i, Y i, (∏ i, w i (x i)) * f x := by
  let φ : (∀ i, Y i) × Y s → (∀ i, Y i) × Y s := fun p => (Function.update p.1 s p.2,p.1 s)
  have hφ : Function.Involutive φ := fun p => by simp [φ]
  have hw (x : ∀ i, Y i) (y : Y s) :
      (∏ i, w i (Function.update x s y i)) * w s (x s) = (∏ i, w i (x i)) * w s y := by
    rw [← mul_prod_erase univ (fun i => w i (Function.update x s y i)) (mem_univ s),
      ← mul_prod_erase univ (fun i => w i (x i)) (mem_univ s), Function.update_self]
    have : ∏ i ∈ univ.erase s, w i (Function.update x s y i) = ∏ i ∈ univ.erase s, w i (x i) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [this]
    ring
  calc
    _ = ∑ p : (∀ i, Y i) × Y s,
        ((∏ i, w i (p.1 i)) * w s p.2) * f (Function.update p.1 s p.2) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    _ = ∑ p : (∀ i, Y i) × Y s, ((∏ i, w i (p.1 i)) * w s p.2) * f p.1 :=
      Fintype.sum_equiv hφ.toPerm _ _ fun p => by
        change _ = ((∏ i, w i (Function.update p.1 s p.2 i)) * w s (p.1 s)) * _
        rw [hw]
        rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      change ∑ y, (∏ i, w i (x i)) * w s y * f x = _
      rw [← sum_mul, ← mul_sum, (h s).total, mul_one]

end products

def flag (P : Prop) : ℝ := if P then 1 else 0
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

theorem flag_all {I : Type} [Fintype I] (P : I → Prop) : ∏ i, flag (P i) = flag (∀ i, P i) := by
  simp [flag, prod_boole]

/-- Independent samples all satisfy a condition with the product of the probabilities. -/
theorem every {A : Type} [Fintype A] (w : A → ℝ) (P : A → Prop) (m : ℕ) :
    (∑ x, w x * flag (P x)) ^ m =
      ∑ a : Fin m → A, (∏ j, w (a j)) * flag (∀ j, P (a j)) := by
  rw [sum_pow', Fintype.piFinset_univ]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib, flag_all]

theorem mean_pow {A : Type} [Fintype A] {w : A → ℝ} (h : IsProb w) (f : A → ℝ)
    (hf : ∀ x, 0 ≤ f x) (m : ℕ) : (∑ x, w x * f x) ^ m ≤ ∑ x, w x * f x ^ m :=
  Real.pow_arith_mean_le_arith_mean_pow univ w f (fun x _ => h.nonneg x) h.total
    (fun x _ => hf x) m

theorem mean_nonneg {A : Type} [Fintype A] {w : A → ℝ} (h : IsProb w) {f : A → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ ∑ x, w x * f x := sum_nonneg fun x _ => mul_nonneg (h.nonneg x) (hf x)

section lists
variable {I : Type} [DecidableEq I] {Y : I → Type} {m : ℕ}

/-- Coordinates in U are taken from the lists and the others from x. -/
def Partial (P : (∀ i, Y i) → Prop) (U : Finset I) (x : ∀ i, Y i) (v : ∀ i, Fin m → Y i) :
    Prop := ∀ k : I → Fin m, P (fun i => if i ∈ U then v i (k i) else x i)

theorem extend (P : (∀ i, Y i) → Prop) {U : Finset I} {s : I} (hs : s ∉ U)
    (x : ∀ i, Y i) (v : ∀ i, Fin m → Y i) (a : Fin m → Y s) :
    Partial P (insert s U) x (Function.update v s a) ↔
      ∀ j, Partial P U (Function.update x s (a j)) v := by
  constructor
  · intro h j k
    specialize h (Function.update k s j)
    convert h using 1
    funext i
    by_cases hi : i = s
    · subst i; simp [hs]
    · simp [hi, Function.update_of_ne]
  · intro h k
    specialize h (k s) k
    convert h using 1
    funext i
    by_cases hi : i = s
    · subst i; simp [hs]
    · simp [hi, Function.update_of_ne]

variable [Fintype I] [∀ i, Fintype (Y i)] {w : ∀ i, Y i → ℝ}

/-- Probability that every choice from the lists at U succeeds. -/
def chance (w : ∀ i, Y i → ℝ) (P : (∀ i, Y i) → Prop) (U : Finset I) (m : ℕ) : ℝ :=
  ∑ x : ∀ i, Y i, (∏ i, w i (x i)) *
    ∑ v : ∀ i, Fin m → Y i, (∏ i, ∏ j, w i (v i j)) * flag (Partial P U x v)

omit [DecidableEq I] [Fintype I] in
theorem lists_prob (h : ∀ i, IsProb (w i)) (i : I) :
    IsProb fun a : Fin m → Y i => ∏ j, w i (a j) :=
  prob_pi (Y := fun _ : Fin m => Y i) fun _ => h i

theorem step (h : ∀ i, IsProb (w i)) (P : (∀ i, Y i) → Prop) {U : Finset I} {s : I}
    (hs : s ∉ U) : chance w P U m ^ m ≤ chance w P (insert s U) m := by
  have hx := prob_pi h
  have hv := prob_pi (lists_prob (m := m) h)
  -- resample coordinate s of x
  have h₁ : chance w P U m = ∑ x : ∀ i, Y i, (∏ i, w i (x i)) *
      ∑ v : ∀ i, Fin m → Y i, (∏ i, ∏ j, w i (v i j)) *
        ∑ y, w s y * flag (Partial P U (Function.update x s y) v) := by
    unfold chance
    rw [← resample h s]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun y _ => by ring
  have hy (x : ∀ i, Y i) (v : ∀ i, Fin m → Y i) :
      0 ≤ ∑ y, w s y * flag (Partial P U (Function.update x s y) v) :=
    mean_nonneg (h s) fun _ => flag_nonneg _
  rw [h₁]
  refine (mean_pow hx _ (fun x => mean_nonneg hv (hy x)) m).trans ?_
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hx.nonneg x)
  refine (mean_pow hv _ (hy x) m).trans (le_of_eq ?_)
  rw [← resample (lists_prob (m := m) h) s fun v => flag (Partial P (insert s U) x v)]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  rw [every]
  exact sum_congr rfl fun a _ => by rw [propext (extend P hs x v a)]

/-- Lists of m independent samples contain only successful choices with probability at least
    the success probability raised to the number of choices. -/
theorem density (h : ∀ i, IsProb (w i)) (P : (∀ i, Y i) → Prop) (m : ℕ) :
    (∑ x : ∀ i, Y i, (∏ i, w i (x i)) * flag (P x)) ^ (m ^ Fintype.card I) ≤
      ∑ v : ∀ i, Fin m → Y i, (∏ i, ∏ j, w i (v i j)) *
        flag (∀ k : I → Fin m, P fun i => v i (k i)) := by
  have hx := prob_pi h
  have hv := prob_pi (lists_prob (m := m) h)
  have key (U : Finset I) :
      (∑ x : ∀ i, Y i, (∏ i, w i (x i)) * flag (P x)) ^ (m ^ U.card) ≤ chance w P U m := by
    induction U using Finset.induction_on with
    | empty =>
      rw [card_empty, pow_zero, pow_one]
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hx.nonneg x)
      rw [← one_mul (flag (P x)), ← hv.total, sum_mul]
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hv.nonneg v)
      unfold flag Partial
      split
      · rw [if_pos fun k => by simpa using ‹P x›]
      · split <;> norm_num
    | insert s U hs ih =>
      rw [card_insert_of_notMem hs, pow_succ, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (mean_nonneg hx fun _ => flag_nonneg _) _) ih m).trans
        (step h P hs)
  refine (key univ).trans (le_of_eq ?_)
  unfold chance Partial
  simp only [mem_univ, if_true]
  rw [← sum_mul, hx.total, one_mul]

/-- The same bound averaged over a further random parameter. -/
theorem density_with {Θ : Type} [Fintype Θ] {π : Θ → ℝ} (hπ : IsProb π)
    (h : ∀ i, IsProb (w i)) (P : Θ → (∀ i, Y i) → Prop) (m : ℕ) :
    (∑ θ, π θ * ∑ x : ∀ i, Y i, (∏ i, w i (x i)) * flag (P θ x)) ^ (m ^ Fintype.card I) ≤
      ∑ θ, π θ * ∑ v : ∀ i, Fin m → Y i, (∏ i, ∏ j, w i (v i j)) *
        flag (∀ k : I → Fin m, P θ fun i => v i (k i)) :=
  (mean_pow hπ _ (fun _ => mean_nonneg (prob_pi h) fun _ => flag_nonneg _) _).trans
    (sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (density h (P θ) m) (hπ.nonneg θ))

end lists

section tables
variable {E : Type} [Fintype E] [DecidableEq E] {F : E → Type} {m : ℕ} {d : E → ℕ}

/-- Replace the first entries of every list. -/
def put (d : E → ℕ) (τ : ∀ e, Fin m → F e) (σ : ∀ e, Fin (d e) → F e) (e : E) (k : Fin m) :
    F e := if h : k.val < d e then σ e ⟨k,h⟩ else τ e k

/-- The first entries of every list. -/
def take (hd : ∀ e, d e ≤ m) (τ : ∀ e, Fin m → F e) (e : E) (i : Fin (d e)) : F e :=
  τ e (Fin.castLE (hd e) i)

theorem prod_split {n m : ℕ} (h : n ≤ m) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ∏ k : Fin m, (if h : k.val < n then a ⟨k,h⟩ else b k) =
      (∏ i, a i) * ∏ k : Fin m, if k.val < n then 1 else b k := by
  have h₁ : ∏ i, a i = ∏ k : Fin m, if h : k.val < n then a ⟨k,h⟩ else 1 := by
    refine Fintype.prod_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
    · intro k hk
      rw [dif_neg]
      exact fun hk' => hk ⟨⟨k,hk'⟩,rfl⟩
    · intro i
      simp
  rw [h₁, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k.val < n <;> simp [hk]

variable [∀ e, Fintype (F e)] {w : ∀ e, F e → ℝ}

/-- Fresh values for the first entries of every list do not change a mean. -/
theorem refill (h : ∀ e, IsProb (w e)) (hd : ∀ e, d e ≤ m) (G : (∀ e, Fin m → F e) → ℝ) :
    ∑ τ : ∀ e, Fin m → F e, (∏ e, ∏ k, w e (τ e k)) *
        ∑ σ : ∀ e, Fin (d e) → F e, (∏ e, ∏ i, w e (σ e i)) * G (put d τ σ) =
      ∑ τ : ∀ e, Fin m → F e, (∏ e, ∏ k, w e (τ e k)) * G τ := by
  let φ : (∀ e, Fin m → F e) × (∀ e, Fin (d e) → F e) →
      (∀ e, Fin m → F e) × (∀ e, Fin (d e) → F e) := fun p => (put d p.1 p.2,take hd p.1)
  have hφ : Function.Involutive φ := by
    intro p
    refine Prod.ext (funext fun e => funext fun k => ?_) (funext fun e => funext fun i => ?_)
    · by_cases hk : k.val < d e <;> simp [φ, put, take, hk]
    · simp [φ, put, take]
  have hw (τ : ∀ e, Fin m → F e) (σ : ∀ e, Fin (d e) → F e) :
      (∏ e, ∏ k, w e (put d τ σ e k)) * ∏ e, ∏ i, w e (take hd τ e i) =
        (∏ e, ∏ k, w e (τ e k)) * ∏ e, ∏ i, w e (σ e i) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    have h₁ : ∏ k, w e (put d τ σ e k) = ∏ k : Fin m, if h : k.val < d e then
        w e (σ e ⟨k,h⟩) else w e (τ e k) := by
      refine prod_congr rfl fun k _ => ?_
      unfold put
      split <;> rfl
    have h₂ : ∏ k, w e (τ e k) = ∏ k : Fin m, if h : k.val < d e then
        w e (take hd τ e ⟨k,h⟩) else w e (τ e k) := by
      refine prod_congr rfl fun k _ => ?_
      split <;> rfl
    rw [h₁, h₂, prod_split (hd e) (fun i => w e (σ e i)) fun k => w e (τ e k),
      prod_split (hd e) (fun i => w e (take hd τ e i)) fun k => w e (τ e k)]
    ring
  have hσ : IsProb fun σ : ∀ e, Fin (d e) → F e => ∏ e, ∏ i, w e (σ e i) :=
    prob_pi fun e => lists_prob h e
  calc
    _ = ∑ p : (∀ e, Fin m → F e) × (∀ e, Fin (d e) → F e),
        ((∏ e, ∏ k, w e (p.1 e k)) * ∏ e, ∏ i, w e (p.2 e i)) * G (put d p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun τ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun σ _ => by ring
    _ = ∑ p : (∀ e, Fin m → F e) × (∀ e, Fin (d e) → F e),
        ((∏ e, ∏ k, w e (p.1 e k)) * ∏ e, ∏ i, w e (p.2 e i)) * G p.1 :=
      Fintype.sum_equiv hφ.toPerm _ _ fun p => by
        change _ = ((∏ e, ∏ k, w e (put d p.1 p.2 e k)) * ∏ e, ∏ i, w e (take hd p.1 e i)) * _
        rw [hw]
        rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun τ _ => ?_
      change ∑ σ : ∀ e, Fin (d e) → F e,
        (∏ e, ∏ k, w e (τ e k)) * (∏ e, ∏ i, w e (σ e i)) * G τ = _
      rw [← sum_mul, ← mul_sum, hσ.total, mul_one]

end tables

section maps

/-- The law v is the image of the weights w under φ. -/
def Pushes {A B : Type} [Fintype A] (w : A → ℝ) (φ : A → B) (v : B → ℝ) : Prop :=
  ∀ y, ∑ x with φ x = y, w x = v y

theorem Pushes.mean {A B : Type} [Fintype A] [Fintype B] {w : A → ℝ} {φ : A → B} {v : B → ℝ}
    (h : Pushes w φ v) (F : B → ℝ) : ∑ x, w x * F (φ x) = ∑ y, v y * F y := by
  rw [← sum_fiberwise_of_maps_to (g := φ) (t := univ) (fun x _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  rw [← h y, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem Pushes.pi {I : Type} [Fintype I] [DecidableEq I] {A B : I → Type} [∀ i, Fintype (A i)]
    {w : ∀ i, A i → ℝ} {φ : ∀ i, A i → B i} {v : ∀ i, B i → ℝ}
    (h : ∀ i, Pushes (w i) (φ i) (v i)) :
    Pushes (fun x : ∀ i, A i => ∏ i, w i (x i)) (fun x i => φ i (x i))
      fun y => ∏ i, v i (y i) := by
  intro y
  simp_rw [← h _ (y _), sum_filter]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_ite_zero]
  simp only [mem_univ, forall_const, funext_iff]

/-- A random function with independent values represents a channel at any fixed input. -/
theorem seed {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {W : A → B → ℝ}
    (h : ∀ a, IsProb (W a)) (a : A) :
    Pushes (fun u : A → B => ∏ x, W x (u x)) (fun u => u a) (W a) := by
  intro b
  have he (u : A → B) : (if u a = b then ∏ x, W x (u x) else 0) =
      ∏ x, if x = a → u x = b then W x (u x) else 0 := by
    rw [prod_ite_zero]
    simp
  rw [sum_filter]
  simp_rw [he]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    fun x y => if x = a → y = b then W x y else 0, prod_eq_single a]
  · simp
  · intro x _ hx
    simp [hx, (h x).total]
  · simp

end maps

end Mean

#print axioms Mean.prob_pi
#print axioms Mean.resample
#print axioms Mean.step
#print axioms Mean.density
#print axioms Mean.density_with
#print axioms Mean.refill
#print axioms Mean.Pushes.mean
#print axioms Mean.Pushes.pi
#print axioms Mean.seed
