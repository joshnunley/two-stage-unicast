import Lipschitz

/-! The least endpoint loss is the distance to the routable demands, in the norm given by
    the largest absolute row or column sum. -/

noncomputable section
open scoped Classical
open Finset Real
namespace TwoStage
variable {S R T : Type} [Fintype S] [Fintype R] [Fintype T]
variable {x y : S → T → ℝ} {a : S → R → ℝ} {b : R → T → ℝ} {g : ℝ}

/-- The larger of the greatest absolute row sum and the greatest absolute column sum. -/
def endpointNorm (z : S → T → ℝ) : ℝ := max (⨆ s, ∑ t, |z s t|) (⨆ t, ∑ s, |z s t|)

theorem endpointNorm_nonneg (z : S → T → ℝ) : 0 ≤ endpointNorm z :=
  le_max_of_le_left (Real.iSup_nonneg fun _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem endpointNorm_le (hg : 0 ≤ g) (z : S → T → ℝ) :
    endpointNorm z ≤ g ↔ (∀ s, ∑ t, |z s t| ≤ g) ∧ ∀ t, ∑ s, |z s t| ≤ g := by
  constructor
  · intro h
    exact ⟨fun s => (le_ciSup (Set.finite_range fun s => ∑ t, |z s t|).bddAbove s).trans
        ((le_max_left _ _).trans h),
      fun t => (le_ciSup (Set.finite_range fun t => ∑ s, |z s t|).bddAbove t).trans
        ((le_max_right _ _).trans h)⟩
  · exact fun h => max_le (Real.iSup_le h.1 hg) (Real.iSup_le h.2 hg)

/-- Reduce every routed demand to at most a given array, scaling its path flows. -/
theorem trim (hx : 0 ≤ x) (P : Routing y a b) :
    Nonempty (Routing (fun s t => min (x s t) (y s t)) a b) := by
  have hy (s : S) (t : T) : 0 ≤ y s t := by
    rw [← P.demand s t]
    exact sum_nonneg fun r _ => P.nonnegative s t r
  let c : S → T → ℝ := fun s t => min (x s t) (y s t) / y s t
  have hc (s : S) (t : T) : 0 ≤ c s t := div_nonneg (le_min (hx s t) (hy s t)) (hy s t)
  have hc' (s : S) (t : T) : c s t ≤ 1 := div_le_one_of_le₀ (min_le_right _ _) (hy s t)
  have hf (s : S) (t : T) (r : R) : c s t * P.flow s t r ≤ P.flow s t r :=
    (mul_le_mul_of_nonneg_right (hc' s t) (P.nonnegative s t r)).trans (one_mul _).le
  refine ⟨⟨fun s t r => c s t * P.flow s t r, fun s t r => mul_nonneg (hc s t)
    (P.nonnegative s t r), fun s t => ?_, fun s r => ?_, fun r t => ?_⟩⟩
  · rw [← mul_sum, P.demand]
    rcases (hy s t).eq_or_lt with h | h
    · rw [← h, mul_zero, min_eq_right (show (0 : ℝ) ≤ x s t from hx s t)]
    · exact div_mul_cancel₀ _ h.ne'
  · exact (sum_le_sum fun t _ => hf s t r).trans (P.first s r)
  · exact (sum_le_sum fun s _ => hf s t r).trans (P.second r t)

/-- A loss budget g is feasible exactly when some routable demand is within distance g. -/
theorem partial_iff_near (hx : 0 ≤ x) (hg : 0 ≤ g) :
    Nonempty (PartialRouting x a b g) ↔
      ∃ y, Nonempty (Routing y a b) ∧ endpointNorm (x - y) ≤ g := by
  constructor
  · rintro ⟨P⟩
    refine ⟨x - P.lost, ⟨P.plan⟩, (endpointNorm_le hg _).mpr ?_⟩
    simp only [sub_sub_cancel, abs_of_nonneg (P.pos _ _)]
    exact ⟨P.sender, P.receiver⟩
  · rintro ⟨y,⟨P⟩,h⟩
    obtain ⟨h₁,h₂⟩ := (endpointNorm_le hg _).mp h
    have hy (s : S) (t : T) : 0 ≤ y s t := by
      rw [← P.demand s t]
      exact sum_nonneg fun r _ => P.nonnegative s t r
    have hl (s : S) (t : T) : x s t - min (x s t) (y s t) ≤ |(x - y) s t| := by
      rcases min_cases (x s t) (y s t) with ⟨e,_⟩ | ⟨e,_⟩
      · rw [e, sub_self]; exact abs_nonneg _
      · rw [e]; exact le_abs_self _
    obtain ⟨Q⟩ := trim hx P
    refine ⟨⟨fun s t => x s t - min (x s t) (y s t), fun s t => sub_nonneg.mpr (min_le_left _ _),
      fun s t => sub_le_self _ (le_min (hx s t) (hy s t)),
      fun s => (sum_le_sum fun t _ => hl s t).trans (h₁ s),
      fun t => (sum_le_sum fun s _ => hl s t).trans (h₂ t), ?_⟩⟩
    convert Q using 1
    funext s t
    exact sub_sub_cancel _ _

/-- The loss is the minimum distance to the set of routable demands. -/
theorem loss_distance (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLeast {g | ∃ y, Nonempty (Routing y a b) ∧ endpointNorm (x - y) = g} (loss x a b) := by
  obtain ⟨⟨h₀,P⟩,hmin⟩ := minimum_loss hx ha hb
  have lower : ∀ y, Nonempty (Routing y a b) → loss x a b ≤ endpointNorm (x - y) := fun y hy =>
    loss_le (endpointNorm_nonneg _)
      ((partial_iff_near hx (endpointNorm_nonneg _)).mpr ⟨y,hy,le_rfl⟩)
  constructor
  · obtain ⟨y,hy,h⟩ := (partial_iff_near hx h₀).mp P
    exact ⟨y,hy,le_antisymm h (lower y hy)⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact lower y hy

variable {X : S → T → Type} {A : S → R → Type} {B : R → T → Type}
variable [∀ s t, Fintype (X s t)] [∀ s r, Fintype (A s r)] [∀ r t, Fintype (B r t)]
variable [∀ s t, Nonempty (X s t)] [∀ s r, Nonempty (A s r)] [∀ r t, Nonempty (B r t)]

/-- A coordinatewise form. If block length n and positive success ρ serve rates x, some routable
    rates are at most log(1/ρ)/n below x in every coordinate. -/
theorem coordinatewise (C : Attempt X A B) {n : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : n • x ≤ size X) (h₁ : size A ≤ n • a) (h₂ : size B ≤ n • b)
    (hs : 0 < success C) :
    ∃ y, Nonempty (Routing y a b) ∧ ∀ s t, |x s t - y s t| ≤ -log (success C) / n := by
  obtain ⟨⟨h₀,P⟩,_⟩ := minimum_loss hx ha hb
  obtain ⟨y,hy,he⟩ := (partial_iff_near hx h₀).mp P
  refine ⟨y,hy,fun s t => ?_⟩
  have hl : loss x a b ≤ -log (success C) / n := by
    rw [le_div_iff₀ hn]
    have := (log_le_iff_le_exp hs).mpr (endpoint_block C hn hx h h₁ h₂)
    linarith
  exact (single_le_sum (f := fun t => |(x - y) s t|) (fun t _ => abs_nonneg _)
    (mem_univ t)).trans ((((endpointNorm_le h₀ _).mp he).1 s).trans hl)

end TwoStage

#print axioms TwoStage.endpointNorm_le
#print axioms TwoStage.trim
#print axioms TwoStage.partial_iff_near
#print axioms TwoStage.loss_distance
#print axioms TwoStage.coordinatewise
