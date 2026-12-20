import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FunProp

/-! A flow through each intermediate relay, with separate link budgets at each stage. -/

noncomputable section
open scoped Classical
open Finset
namespace TwoStage

variable {S R T : Type}
variable [Fintype S] [Fintype R] [Fintype T]

abbrev Weights (S R T : Type) := S → T → R → ℝ
abbrev Usage (S R T : Type) := (S → R → ℝ) × (R → T → ℝ)

def loads (S R T : Type) [Fintype S] [Fintype T] :
    Weights S R T →ₗ[ℝ] Usage S R T where
  toFun w := (fun s r => ∑ t, w s t r, fun r t => ∑ s, w s t r)
  map_add' w v := by
    apply Prod.ext <;> funext i j <;> simp [sum_add_distrib]
  map_smul' c w := by
    apply Prod.ext <;> funext i j <;> simp [mul_sum]

def assignments (R : Type) [Fintype R] (x : S → T → ℝ) : Set (Weights S R T) :=
  Set.Icc 0 (fun s t _ => x s t) ∩ ⋂ s, ⋂ t, {w | ∑ r, w s t r = x s t}

def usages (R : Type) [Fintype R] (x : S → T → ℝ) : Set (Usage S R T) :=
  loads S R T '' assignments R x

structure Routing (x : S → T → ℝ) (a : S → R → ℝ) (b : R → T → ℝ) where
  flow : Weights S R T
  nonnegative : ∀ s t r, 0 ≤ flow s t r
  demand : ∀ s t, ∑ r, flow s t r = x s t
  first : ∀ s r, ∑ t, flow s t r ≤ a s r
  second : ∀ r t, ∑ s, flow s t r ≤ b r t

variable (R) in
theorem compact_usages (x : S → T → ℝ) : IsCompact (usages R x) := by
  apply IsCompact.image _ (loads S R T).continuous_of_finiteDimensional
  apply isCompact_Icc.inter_right
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_eq (continuous_finsetSum _ (fun _ _ => by fun_prop)) continuous_const

variable (R) in
theorem convex_usages (x : S → T → ℝ) : Convex ℝ (usages R x) := by
  apply Convex.linear_image
  apply (convex_Icc _ _).inter
  intro w hw v hv a b _ _ hab
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hw hv ⊢
  intro s t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hw, hv,
    ← add_mul, hab, one_mul]

theorem of_intersection {x : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ}
    (h : ¬ Disjoint (Set.Iic (a,b)) (usages R x)) :
    Nonempty (Routing x a b) := by
  obtain ⟨_,hcap,w,⟨hw,hd⟩,rfl⟩ := Set.not_disjoint_iff.mp h
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hd
  exact ⟨⟨w,hw.1,hd,hcap.1,hcap.2⟩⟩

end TwoStage

#print axioms TwoStage.compact_usages
#print axioms TwoStage.convex_usages
#print axioms TwoStage.of_intersection
