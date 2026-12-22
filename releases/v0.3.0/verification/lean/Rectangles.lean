import Averages

/-! A product of independent lists lies in the successful set with probability at least
    the density raised to the number of corners. Entries of each list may repeat. -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Rectangles
variable {I : Type} {Y : I → Type} {m : ℕ}

abbrev Lists (Y : I → Type) (m : ℕ) := ∀ i, Fin m → Y i

def Good (P : (∀ i, Y i) → Prop) (v : Lists Y m) : Prop :=
  ∀ k : I → Fin m, P (fun i => v i (k i))

def partialGood (P : (∀ i, Y i) → Prop) (U : Finset I)
    (x : ∀ i, Y i) (v : Lists Y m) : Prop :=
  ∀ k : I → Fin m, P (fun i => if i ∈ U then v i (k i) else x i)

theorem extend (P : (∀ i, Y i) → Prop) {U : Finset I} {s : I} (hs : s ∉ U)
    (x : ∀ i, Y i) (v : Lists Y m) (a : Fin m → Y s) :
    partialGood P (insert s U) x (Function.update v s a) ↔
      ∀ j, partialGood P U (Function.update x s (a j)) v := by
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

variable [Fintype I] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]

def prob (P : (∀ i, Y i) → Prop) (U : Finset I) (m : ℕ) :=
  𝔼 x, 𝔼 v : Lists Y m, flag (partialGood P U x v)

theorem step (P : (∀ i, Y i) → Prop) {U : Finset I} {s : I} (hs : s ∉ U)
    (hm : 1 ≤ m) : (prob P U m) ^ m ≤ prob P (insert s U) m := by
  let f := fun x (v : Lists Y m) => flag (partialGood P U x v)
  let g := fun x v => 𝔼 y : Y s, f (Function.update x s y) v
  have h : prob P U m = 𝔼 x, 𝔼 v, g x v := by
    unfold prob
    rw [refresh s (fun x => 𝔼 v, f x v)]
    exact expect_congr rfl fun x _ => expect_comm _ _ _
  have hg : ∀ x v, 0 ≤ g x v := fun _ _ => expect_nonneg fun _ _ => flag_pos _
  rw [h]
  refine (mean_pow _ (fun x => expect_nonneg fun v _ => hg x v) m hm).trans ?_
  refine expect_le_expect fun x _ => (mean_pow _ (hg x) m hm).trans ?_
  rw [refresh s (fun v : Lists Y m => flag (partialGood P (insert s U) x v))]
  apply le_of_eq
  refine expect_congr rfl fun v _ => ?_
  rw [show g x v = 𝔼 y : Y s, flag (partialGood P U (Function.update x s y) v) from rfl,
    all_choices]
  exact expect_congr rfl fun a _ => congrArg flag (propext (extend P hs x v a).symm)

theorem lower (P : (∀ i, Y i) → Prop) (U : Finset I) (hm : 1 ≤ m) :
    (𝔼 x, flag (P x)) ^ (m ^ U.card) ≤ prob P U m := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  induction U using Finset.induction_on with
  | empty => simp [prob, partialGood]
  | @insert s U hs ih =>
    rw [card_insert_of_notMem hs, pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (expect_nonneg (fun _ _ => flag_pos _)) _) ih m).trans
      (step P hs hm)

theorem density (P : (∀ i, Y i) → Prop) (hm : 1 ≤ m) :
    ((Fintype.card {x // P x} : ℝ) / Fintype.card (∀ i, Y i)) ^ (m ^ Fintype.card I) ≤
      (Fintype.card {v : Lists Y m // Good P v} : ℝ) / Fintype.card (Lists Y m) := by
  rw [← flag_count, ← flag_count]
  simpa [prob, partialGood, Good] using lower P univ hm

end Rectangles

#print axioms Rectangles.extend
#print axioms Rectangles.step
#print axioms Rectangles.lower
#print axioms Rectangles.density
