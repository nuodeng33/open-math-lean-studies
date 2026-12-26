module

public import TensorFrontiers.TR19.Effective.Projection.Rows

/-! Bounding a union over every legal pivot at one polynomial degree. -/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.Exact StructureCompetition.RealProjection Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective.Projection

/-- At most b pivots occur at the current node. Stopping immediately and
visiting the union of the children are both allowed. -/
def sweepBound (lower : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => lower b
  | k + 1, b => max (lower b) (headsBound b + b * sweepBound lower k (nextBound b))

variable {ι : Type} {b c : ℕ}

private theorem family_union [DecidableEq (ZPoly ι)] {U V : Finset (ZPoly ι)}
    (hu : Family b U) (hv : Family c V) :
    Family (b + c) (U ∪ V) := by
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hu.1 hv.1),?_⟩
  intro p hp
  rcases Finset.mem_union.mp hp with hl | hr
  · exact (hu.2 p hl).mono (Nat.le_add_right ..)
  exact (hv.2 p hr).mono (Nat.le_add_left ..)

private theorem family_many [DecidableEq (ZPoly ι)] {α : Type} {T : Finset α} {f : α → Finset (ZPoly ι)}
    (ht : T.card ≤ b) (hf : ∀ i ∈ T, Family c (f i)) :
    Family (b * c) (T.biUnion f) := by
  constructor
  · exact (Finset.card_biUnion_le_card_mul T f c (fun i hi => (hf i hi).1)).trans
      (Nat.mul_le_mul_right _ ht)
  intro p hp
  obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
  have hb : 0 < b := (Finset.card_pos.mpr ⟨i,hi⟩).trans_le ht
  exact ((hf i hi).2 p hp).mono (Nat.le_mul_of_pos_left c hb)

theorem layer_card {S : Finset (ZPoly ι)[X]} (h : Rows b S) (d : ℕ) :
    (layer S d).card ≤ b :=
  (Finset.card_filter_le _ _).trans h.1

/-- The actual number of recursive calls can be smaller than the budget.
This also covers early termination when the current layer is empty. -/
theorem sweep_family {lower : Finset (ZPoly ι)[X] → Finset (ZPoly ι)}
    {limit : ℕ → ℕ} (hl : ∀ {n T}, Rows n T → Family (limit n) (lower T))
    (d k : ℕ) {j : ℕ} (hj : j ≤ k) {S : Finset (ZPoly ι)[X]} (h : Rows b S) :
    Family (sweepBound limit k b) (sweep d lower j S) := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  induction k generalizing b S j with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hj, sweep, sweepBound]
    exact hl h
  | succ k ih =>
    rw [sweepBound]
    cases j with
    | zero =>
      rw [sweep]
      exact (hl h).mono (le_max_left ..)
    | succ j =>
      rw [sweep]
      split
      · exact (hl h).mono (le_max_left ..)
      apply Family.mono _ (le_max_right ..)
      refine family_union (heads_family h) (family_many (layer_card h d) ?_)
      intro p hp
      exact ih (Nat.le_of_succ_le_succ hj) (next_rows h (Finset.mem_filter.mp hp).1)

end TensorFrontiers.TR19.Effective.Projection
