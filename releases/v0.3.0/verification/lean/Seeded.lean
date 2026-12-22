import Reindex

/-! Deterministic part of the noisy parallel reduction. Channel seeds act
on a fixed input. Only the last seed of each link is public. -/
namespace TwoStage.Seeded
variable {S R T : Type}
variable {X : S → T → Type} {A Y U : S → R → Type} {B Z V : R → T → Type}

structure Network (X : S → T → Type) (A Y U : S → R → Type) (B Z V : R → T → Type) where
  send : ∀ s r, (∀ t, X s t) → A s r
  first : ∀ s r, A s r → U s r → Y s r
  relay : ∀ r t, (∀ s, Y s r) → B r t
  second : ∀ r t, B r t → V r t → Z r t
  read : ∀ t, (∀ r, Z r t) → ∀ s, X s t

variable (C : Network X A Y U B Z V)
variable (w : Samples X) (u : ∀ s r, ℕ → U s r) (v : ∀ r t, ℕ → V r t)
variable (d : S → T → ℕ) (p : S → R → ℕ) (q : R → T → ℕ) (last : ℕ)

def obs (i : S → ℕ) (k : S → R → ℕ) (l : R → T → ℕ) (t : T) (r : R) :=
  C.second r t (C.relay r t fun s =>
    C.first s r (C.send s r (w s (i s))) (u s r (k s r))) (v r t (l r t))

def Good : Prop :=
  ∀ (i : S → ℕ) (k : S → R → ℕ) (l : R → T → ℕ),
    (∀ s, i s ≤ last) → (∀ s r, k s r ≤ last) → (∀ r t, l r t ≤ last) →
    ∀ t s, C.read t (obs C w u v i k l t) s = w s (i s) t

def rows (t : T) (j : ℕ) (s : S) :=
  if j < d s t then d s t - 1 - j else last

def leftSeed (t : T) (j : ℕ) (s : S) (r : R) :=
  if j < q r t then last else rows d last t j s

def rightSeed (j : ℕ) (r : R) (t : T) :=
  if j < q r t then j else last

def firstRecord : Copies Y p := fun s r i =>
  C.first s r (C.send s r (w s i.val)) (u s r i.val)

def secondRecord : Copies Z q := fun r t j =>
  C.second r t (C.relay r t fun s =>
    C.first s r (C.send s r (w s (rows d last t j.val s))) (u s r last)) (v r t j.val)

/-- The decoder receives the records and only the spare rows and seeds. -/
def reproduce (h : Prices d p q) (base : Inputs X) (spareU : ∀ s r, U s r)
    (spareV : ∀ r t, V r t) (f : Copies Y p) (g : Copies Z q) (t : T) (j : ℕ) (r : R) :=
  if hj : j < q r t then g r t ⟨j,hj⟩ else
    C.second r t (C.relay r t fun s =>
      if hs : j < d s t then f s r ⟨d s t - 1 - j,by have := h s r t; omega⟩
      else C.first s r (C.send s r (base s)) (spareU s r)) (spareV r t)

def replay (h : Prices d p q) :=
  reproduce C d p q h (fun s => w s last) (fun s r => u s r last) (fun r t => v r t last)
    (firstRecord C w u p) (secondRecord C w u v d q last)

theorem simulate (h : Prices d p q) (t : T) (j : ℕ) :
    replay C w u v d p q last h t j =
    obs C w u v (rows d last t j) (leftSeed d q last t j) (rightSeed q last j) t := by
  funext r
  unfold replay reproduce obs
  by_cases hj : j < q r t
  · simp only [dif_pos hj, secondRecord, leftSeed, rightSeed, if_pos hj]
  · simp only [dif_neg hj, leftSeed, rightSeed, if_neg hj]
    apply congrArg (fun y => C.second r t (C.relay r t y) (v r t last))
    funext s
    by_cases hs : j < d s t
    · simp only [dif_pos hs,firstRecord,rows,if_pos hs]
    · simp only [dif_neg hs,rows,if_neg hs]

theorem recover (h : Prices d p q) (hd : ∀ s t, d s t ≤ last)
    (hq : ∀ r t, q r t ≤ last) (good : Good C w u v last)
    (s : S) (t : T) (i : Fin (d s t)) :
    C.read t (replay C w u v d p q last h t (d s t - 1 - i.val)) s = w s i.val t := by
  let j := d s t - 1 - i.val
  have hi (a : S) : rows d last t j a ≤ last := by
    have := hd a t
    unfold rows
    split <;> omega
  have hk (a : S) (r : R) : leftSeed d q last t j a r ≤ last := by
    unfold leftSeed
    split
    · exact le_rfl
    · exact hi a
  have hl (r : R) (b : T) : rightSeed q last j r b ≤ last := by
    have := hq r b
    unfold rightSeed
    split <;> omega
  have he : rows d last t j s = i.val := by
    unfold rows j
    rw [if_pos (by omega)]
    omega
  rw [simulate, good _ _ _ hi hk hl, he]

end TwoStage.Seeded
#print axioms TwoStage.Seeded.Network
#print axioms TwoStage.Seeded.simulate
#print axioms TwoStage.Seeded.recover
