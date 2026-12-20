import EntAlphabet

/-! The two directions of the conditional chain rule used for price layers. -/

noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Information
variable {Ω : Type}
variable {I : Type} [Fintype I]

def joint (f : I → Setoid Ω) : Setoid Ω := univ.inf f

theorem joint_le (f : I → Setoid Ω) (i : I) : joint f ≤ f i := inf_le (mem_univ i)

theorem le_joint {a : Setoid Ω} {f : I → Setoid Ω} (h : ∀ i, a ≤ f i) :
    a ≤ joint f := Finset.le_inf fun i _ => h i

omit [Fintype I] in
theorem relates_inf (s : Finset I) (f : I → Setoid Ω) (x y : Ω) :
    (s.inf f).r x y ↔ ∀ i ∈ s, (f i).r x y := by
  induction s using Finset.induction_on with
  | empty => exact iff_of_true (by rw [inf_empty]; trivial) (by simp)
  | @insert a s ha ih =>
    rw [inf_insert]
    change ((f a).r x y ∧ (s.inf f).r x y) ↔ _
    simp only [ih, forall_mem_insert]

theorem relates (f : I → Setoid Ω) (x y : Ω) :
    (joint f).r x y ↔ ∀ i, (f i).r x y := by
  rw [joint, relates_inf]
  simp

variable [Fintype Ω]

theorem chain (a b k : Setoid Ω) :
    given (a ⊓ b) k = given a (b ⊓ k) + given b k := by
  simp only [given,inf_assoc]
  ring

omit [Fintype I] in
theorem upper_on (s : Finset I) (f : I → Setoid Ω) (k : Setoid Ω) :
    given (s.inf f) k ≤ ∑ i ∈ s, given (f i) k := by
  induction s using Finset.induction_on with
  | empty => simp [given]
  | @insert a s ha ih =>
    rw [inf_insert, chain, sum_insert ha]
    exact add_le_add (drop _ inf_le_right) ih

theorem upper (f : I → Setoid Ω) (k : Setoid Ω) :
    given (joint f) k ≤ ∑ i, given (f i) k := upper_on univ f k

theorem lower (f g : I → Setoid Ω) (k : Setoid Ω) (hk : ∀ i, g i ≤ k)
    (hf : ∀ i j, i ≠ j → g i ≤ f j) :
    ∑ i, given (f i) (g i) ≤ given (joint f) k := by
  unfold joint
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [given]
  | @insert a s ha ih =>
    rw [inf_insert, chain, sum_insert ha]
    exact add_le_add (drop _ (le_inf (Finset.le_inf fun j hj =>
      hf a j (by rintro rfl; exact ha hj)) (hk a))) ih

variable [Nonempty Ω]

omit [Fintype I] in
theorem subadd_on (s : Finset I) (f : I → Setoid Ω) :
    H (s.inf f) ≤ ∑ i ∈ s, H (f i) := by simpa [given] using upper_on s f ⊤

theorem subadd (f : I → Setoid Ω) :
    H (joint f) ≤ ∑ i, H (f i) := subadd_on univ f

end Information

#print axioms Information.joint_le
#print axioms Information.le_joint
#print axioms Information.relates_inf
#print axioms Information.relates
#print axioms Information.chain
#print axioms Information.upper_on
#print axioms Information.upper
#print axioms Information.lower
#print axioms Information.subadd_on
#print axioms Information.subadd
