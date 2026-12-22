import Counting
import Mathlib.Data.ZMod.Basic

/-! With three directed stages the ratio of coding to routing can be arbitrarily large.
    This is the example of Harvey, Kleinberg and Lehman with its side links subdivided. -/

noncomputable section
open scoped Classical
open Finset Real
namespace ThreeStage
open TwoStage

variable {S R Q T : Type}

/-- An exact code with two layers of relays. -/
structure Code (X : S → T → Type) (A : S → R → Type) (M : R → Q → Type) (B : Q → T → Type) where
  send : ∀ s r, (∀ t, X s t) → A s r
  relay : ∀ r q, (∀ s, A s r) → M r q
  relay' : ∀ q t, (∀ r, M r q) → B q t
  read : ∀ t, (∀ q, B q t) → ∀ s, X s t
  correct : ∀ (x : ∀ s t, X s t) t, read t (fun q => relay' q t fun r => relay r q fun s =>
    send s r (x s)) = fun s => x s t

variable [Fintype S] [Fintype R] [Fintype Q] [Fintype T]

/-- A fractional routing through the same three stages. -/
structure Routing (x : S → T → ℝ) (a : S → R → ℝ) (m : R → Q → ℝ) (b : Q → T → ℝ) where
  flow : S → T → R → Q → ℝ
  nonnegative : ∀ s t r q, 0 ≤ flow s t r q
  demand : ∀ s t, ∑ r, ∑ q, flow s t r q = x s t
  first : ∀ s r, ∑ t, ∑ q, flow s t r q ≤ a s r
  middle : ∀ r q, ∑ s, ∑ t, flow s t r q ≤ m r q
  last : ∀ q t, ∑ s, ∑ r, flow s t r q ≤ b q t

section bits
/-- One bit if p holds and nothing otherwise. -/
def Bit (p : Prop) := {z : ZMod 2 // ¬p → z = 0}
instance (p : Prop) : Fintype (Bit p) := by unfold Bit; infer_instance
instance (p : Prop) : Nonempty (Bit p) := ⟨⟨0,fun _ => rfl⟩⟩
def bit (p : Prop) (z : ZMod 2) : Bit p := ⟨if p then z else 0,fun h => if_neg h⟩

theorem bit_value {p : Prop} (h : p) (z : ZMod 2) : (bit p z).val = z := if_pos h

theorem bit_two {p : Prop} (h : p) : Fintype.card (Bit p) = 2 := by
  let e : Bit p ≃ ZMod 2 := ⟨Subtype.val,bit p,fun _ => Subtype.ext (if_pos h),fun _ => if_pos h⟩
  rw [Fintype.card_congr e, ZMod.card]

theorem bit_one {p : Prop} (h : ¬p) : Fintype.card (Bit p) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨bit p 0,fun x => Subtype.ext ((x.property h).trans (if_neg h).symm)⟩
end bits

variable {I : Type} [Fintype I]

/-- Source i has one bit for sink i. The relay none is the common link in both relay layers.
    The relay some (i,j) carries the bit of source i toward sink j, for i ≠ j. -/
def X (i j : I) := Bit (i = j)
def A (i : I) (r : Option (I × I)) := Bit (∀ c, r = some c → c.1 = i ∧ c.1 ≠ c.2)
def M (r q : Option (I × I)) := Bit (r = q)
def B (q : Option (I × I)) (j : I) := Bit (∀ c, q = some c → c.2 = j ∧ c.1 ≠ c.2)

instance (i j : I) : Fintype (X i j) := inferInstanceAs (Fintype (Bit _))
instance (i : I) (r) : Fintype (A i r) := inferInstanceAs (Fintype (Bit _))
instance (r q : Option (I × I)) : Fintype (M r q) := inferInstanceAs (Fintype (Bit _))
instance (q) (j : I) : Fintype (B q j) := inferInstanceAs (Fintype (Bit _))

/-- The common link carries the sum of all bits. Sink j receives the other bits separately. -/
def xor : Code (X (I := I)) A M B where
  send i r w := bit _ (w i).val
  relay r q y := bit _ (match r with
    | none => ∑ i, (y i).val
    | some c => (y c.1).val)
  relay' q j y := bit _ (y q).val
  read j z i := bit _ ((z none).val - ∑ i with i ≠ j, (z (some (i,j))).val)
  correct w j := by
    funext i
    apply Subtype.ext
    by_cases hi : i = j
    · subst hi
      rw [bit_value rfl, bit_value (by simp), bit_value rfl]
      have h₁ (k : I) : (bit (∀ c, (none : Option (I × I)) = some c → c.1 = k ∧ c.1 ≠ c.2)
          (w k k).val).val = (w k k).val := bit_value (by simp) _
      have h₂ (k : I) (hk : k ≠ i) : (bit (∀ c, some (k,i) = some c → c.2 = i ∧ c.1 ≠ c.2)
          (bit (some (k,i) = some (k,i)) (bit (∀ c, some (k,i) = some c → c.1 = k ∧ c.1 ≠ c.2)
            (w k k).val).val).val).val = (w k k).val := by
        rw [bit_value (by rintro _ ⟨⟩; exact ⟨rfl,hk⟩), bit_value rfl,
          bit_value (by rintro _ ⟨⟩; exact ⟨rfl,hk⟩)]
      simp only [h₁]
      rw [sum_congr rfl fun k hk => h₂ k (mem_filter.mp hk).2, filter_ne', sub_eq_iff_eq_add]
      exact (add_sum_erase univ (fun k => (w k k).val) (mem_univ i)).symm
    · exact (if_neg hi).trans ((w i j).property hi).symm

/-- Every routing within the same budgets sends at most one bit in total. If each pair
    receives the same amount θ then the number of pairs times θ is at most one bit. -/
theorem routed_total {x : I → I → ℝ} (P : Routing x (size (A (I := I))) (size M) (size B)) :
    ∑ i, x i i ≤ log 2 := by
  have zero (i : I) (r q : Option (I × I)) (h : ¬ (r = none ∧ q = none)) :
      P.flow i i r q = 0 := by
    refine le_antisymm ?_ (P.nonnegative i i r q)
    by_cases hr : r = q
    · subst hr
      obtain ⟨c,rfl⟩ : ∃ c, r = some c := Option.ne_none_iff_exists'.mp fun e => h ⟨e,e⟩
      by_cases h₁ : c.1 = i ∧ c.1 ≠ c.2
      · have h₂ : ¬ ∀ c', some c = some c' → c'.2 = i ∧ c'.1 ≠ c'.2 := fun h' =>
          h₁.2 (h₁.1.trans (h' c rfl).1.symm)
        have hh := P.last (some c) i
        rw [size, show Fintype.card (B (some c) i) = 1 from bit_one h₂, Nat.cast_one,
          log_one] at hh
        exact ((single_le_sum (f := fun r => P.flow i i r (some c))
          (fun r _ => P.nonnegative i i r _) (mem_univ (some c))).trans
          (single_le_sum (f := fun s => ∑ r, P.flow s i r (some c))
            (fun s _ => sum_nonneg fun r _ => P.nonnegative s i r _) (mem_univ i))).trans hh
      · have h₂ : ¬ ∀ c', some c = some c' → c'.1 = i ∧ c'.1 ≠ c'.2 := fun h' => h₁ (h' c rfl)
        have hh := P.first i (some c)
        rw [size, show Fintype.card (A i (some c)) = 1 from bit_one h₂, Nat.cast_one,
          log_one] at hh
        exact ((single_le_sum (f := fun q => P.flow i i (some c) q)
          (fun q _ => P.nonnegative i i _ q) (mem_univ (some c))).trans
          (single_le_sum (f := fun t => ∑ q, P.flow i t (some c) q)
            (fun t _ => sum_nonneg fun q _ => P.nonnegative i t _ q) (mem_univ i))).trans hh
    · have hh := P.middle r q
      rw [size, show Fintype.card (M r q) = 1 from bit_one hr, Nat.cast_one, log_one] at hh
      exact ((single_le_sum (f := fun t => P.flow i t r q)
        (fun t _ => P.nonnegative i t r q) (mem_univ i)).trans
        (single_le_sum (f := fun s => ∑ t, P.flow s t r q)
          (fun s _ => sum_nonneg fun t _ => P.nonnegative s t r q) (mem_univ i))).trans hh
  have hx (i : I) : x i i = P.flow i i none none := by
    rw [← P.demand i i, sum_eq_single none, sum_eq_single none]
    · exact fun q _ hq => zero i none q fun h => hq h.2
    · simp
    · exact fun r _ hr => sum_eq_zero fun q _ => zero i r q fun h => hr h.1
    · simp
  calc
    _ = ∑ i, P.flow i i none none := sum_congr rfl fun i _ => hx i
    _ ≤ ∑ i, ∑ t, P.flow i t none none := sum_le_sum fun i _ =>
      single_le_sum (f := fun t => P.flow i t none none) (fun t _ => P.nonnegative i t _ _)
        (mem_univ i)
    _ ≤ size M (none : Option (I × I)) none := P.middle none none
    _ = log 2 := by
      rw [size, show Fintype.card (M (none : Option (I × I)) none) = 2 from bit_two rfl]
      norm_num

/-- The code delivers one bit to every pair. A routing that serves a fraction θ of these
    demands within the same budgets has θ at most one over the number of pairs. -/
theorem coding_gap {θ : ℝ} (P : Routing (θ • size (X (I := I))) (size (A (I := I)))
    (size M) (size B)) : Fintype.card I * θ ≤ 1 := by
  have h := routed_total P
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hs (i : I) : size (X (I := I)) i i = log 2 := by
    rw [size, show Fintype.card (X i i) = 2 from bit_two rfl]
    norm_num
  simp only [Pi.smul_apply, smul_eq_mul, hs, sum_const, card_univ, nsmul_eq_mul] at h
  rw [← mul_assoc] at h
  exact le_of_mul_le_mul_right (h.trans (one_mul _).ge) hl

end ThreeStage

#print axioms ThreeStage.xor
#print axioms ThreeStage.routed_total
#print axioms ThreeStage.coding_gap
