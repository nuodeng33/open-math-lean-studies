import NormMoves

namespace NormTensor

open Finset
noncomputable section

variable {k n : ℕ} {R : Type*} [CommRing R]

variable {I : Type*} [DecidableEq I] {V A B : Finset I} {r : ℕ}
    {g : Finset I → R}

def between (V A : Finset I) := V.powerset.filter (fun U => A ⊆ U)

@[simp] theorem mem_between {U : Finset I} : U ∈ between V A ↔ U ⊆ V ∧ A ⊆ U := by
  simp [between]

theorem toggle (g : Finset I → R) (p : I) (V A : Finset I) :
    (∑ U ∈ between V A, if p ∈ V \ U then g (insert p U) else 0) =
    ∑ U ∈ between V A, if p ∈ U \ A then g U else 0 := by
  rw [←sum_filter, ←sum_filter]
  refine sum_nbij' (fun U => insert p U) (fun U => U.erase p) ?_ ?_ ?_ ?_ ?_
  · intro U hu
    simp only [mem_filter, mem_between, mem_sdiff] at hu
    exact mem_filter.mpr ⟨mem_between.mpr ⟨insert_subset_iff.mpr ⟨hu.2.1, hu.1.1⟩,
      hu.1.2.trans (subset_insert p U)⟩,
      mem_sdiff.mpr ⟨mem_insert_self p U, fun h => hu.2.2 (hu.1.2 h)⟩⟩
  · intro U hu
    simp only [mem_filter, mem_between, mem_sdiff] at hu
    exact mem_filter.mpr ⟨mem_between.mpr ⟨(erase_subset p U).trans hu.1.1,
      subset_erase.mpr ⟨hu.1.2,hu.2.2⟩⟩,
      mem_sdiff.mpr ⟨hu.1.1 hu.2.1, notMem_erase _ _⟩⟩
  · intro U hu
    exact erase_insert (mem_sdiff.mp (mem_filter.mp hu).2).2
  · intro U hu
    exact insert_erase (mem_sdiff.mp (mem_filter.mp hu).2).1
  · intro U _; rfl

theorem doubleCount (g : Finset I → R) (V A : Finset I) :
    (∑ U ∈ between V A, ∑ p ∈ V \ U, g (insert p U)) =
    ∑ U ∈ between V A, ((U \ A).card : R) * g U := by
  calc
    _ = ∑ U ∈ between V A, ∑ p ∈ V, if p ∈ V \ U then g (insert p U) else 0 := by
      refine sum_congr rfl fun U _ => ?_
      rw [←sum_filter]
      congr 1
      ext p
      simp
    _ = ∑ U ∈ between V A, ∑ p ∈ V, if p ∈ U \ A then g U else 0 := by
      rw [sum_comm, sum_comm (s := between V A) (t := V)
          (f := fun U p => if p ∈ U \ A then g U else 0)]
      exact sum_congr rfl (fun p _ => toggle g p V A)
    _ = _ := by
      refine sum_congr rfl fun U hu => ?_
      rw [←sum_filter]
      have sub := (mem_between.mp hu).1
      have small : V.filter (fun p => p ∈ U \ A) = U \ A := by
        ext p
        exact ⟨fun h => (mem_filter.mp h).2,
          fun h => mem_filter.mpr ⟨sub (mem_sdiff.mp h).1, h⟩⟩
      rw [small]
      simp [nsmul_eq_mul]

variable [IsDomain R] [CharZero R]

def Layer (g : Finset I → R) (V : Finset I) (r : ℕ) : Prop :=
  ∀ U ⊆ V, g U ≠ 0 → U.card = r

def Lower (g : Finset I → R) (V : Finset I) : Prop :=
  ∀ U ⊆ V, ∑ p ∈ V \ U, g (insert p U) = 0

theorem forced (h : Layer g V r) (e : Lower g V) (ha : A.card < r) :
    ∑ U ∈ between V A, g U = 0 := by
  have z : ((r - A.card : ℕ) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt ha)
  apply (mul_eq_zero.mp (show ((r - A.card : ℕ) : R) * (∑ U ∈ between V A, g U) = 0 from ?_)).resolve_left z
  rw [mul_sum]
  calc
    _ = ∑ U ∈ between V A, ((U \ A).card : R) * g U := by
      refine sum_congr rfl fun U hu => ?_
      obtain ⟨h1,h2⟩ := mem_between.mp hu
      by_cases he : g U = 0
      · simp [he]
      · rw [card_sdiff_of_subset h2, h U h1 he]
    _ = _ := by
      rw [← doubleCount]
      exact sum_eq_zero (fun U hu => e U (mem_between.mp hu).1)

def restricted (g : Finset I → R) (V A B : Finset I) : R :=
  ∑ U ∈ between V A, if Disjoint B U then g U else 0

omit [IsDomain R] [CharZero R] in
theorem split_restrict (p : I) (g : Finset I → R) (V A B : Finset I) :
    restricted g V A (insert p B) =
        restricted g V A B - restricted g V (insert p A) B := by
  unfold restricted between
  simp only [sum_filter, insert_subset_iff, ←sum_sub_distrib]
  apply sum_congr rfl
  intro U _
  by_cases h : p ∈ U <;> by_cases q : A ⊆ U <;> simp [h,q]

theorem restrict_zero (h : Layer g V r) (e : Lower g V) (hc : A.card + B.card < r) :
    restricted g V A B = 0 := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
      simp only [card_empty, add_zero] at hc
      simpa [restricted] using forced h e hc
  | @insert p B hp ih =>
      rw [card_insert_of_notMem hp] at hc
      have hle : (insert p A).card ≤ A.card + 1 := card_insert_le _ _
      rw [split_restrict, ih (A := A) (by omega), ih (A := insert p A) (by omega), sub_zero]

end
end NormTensor
