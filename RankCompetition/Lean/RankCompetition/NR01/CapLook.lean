module

public import RankCompetition.NR01.CapAddress

/-!
Lookup on a cut column. An original five-set survives when its bit is clear. A four-set on the boundary is contained in exactly one distinct removed cell.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine CapGeometry
variable {bs : List Chunk} {w p t : ℕ}

theorem old_test (b : BitRow bs w t) (p c : ℕ) :
    hit t (originals p bs c) ↔ ∃ X ∈ maskRest p w, code X = c := by
  rw [originals,hit_any]
  constructor
  · rintro ⟨i,hi,hh⟩
    obtain ⟨hi,he⟩ := List.mem_filter.mp hi
    have il := List.mem_range.mp hi
    have hx : ¬w.testBit i := by
      rw [← b.digits i il]
      exact (hit_minus b.active).mp hh
    refine ⟨_,mem_image.mpr ⟨⟨i,il⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩,?_⟩
    exact (core_eq p ⟨i,il⟩).symm.trans (beq_iff_eq.mp he)
  rintro ⟨X,hX,rfl⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
  refine ⟨i.val,List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,beq_iff_eq.mpr (core_eq p i)⟩,?_⟩
  apply (hit_minus b.active).mpr
  unfold hit
  rw [b.digits _ i.isLt]
  exact (mem_filter.mp hi).2

theorem containing_iff (p : ℕ) (R : Finset (Fin 9)) (i : Fin 30) :
    i.val ∈ containing p (code R) ↔ R ⊆ maskCell p i := by
  simp only [containing,List.mem_filter,List.mem_range,beq_iff_eq,core_eq,
    and_iff_right i.isLt,code_subset]

theorem boundary_test (b : BitRow bs w t) (p : ℕ) (R : Finset (Fin 9)) :
    hit t (boundary p bs (code R)) ↔ (hits (maskPart p w) R).card = 1 := by
  simp only [boundary,hit_any,card_eq_one]
  constructor
  · rintro ⟨i,hi,h⟩
    let u : Fin 30 := ⟨i,List.mem_range.mp (List.mem_filter.mp hi).1⟩
    have hh := h
    rw [hit,Nat.testBit_and,Bool.and_eq_true] at hh
    refine ⟨maskCell p u,?_⟩
    ext X
    rw [mem_hits,mem_singleton]
    constructor
    · rintro ⟨hX,hR⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hX
      by_contra hn
      have hz := (hit_all b.active).mp hh.2 v.val
        (List.mem_filter.mpr ⟨(containing_iff p R v).mpr hR,by
          change (core p v.val != core p u.val) = true
          simp [core_eq,code_inj.eq_iff,hn]⟩)
      exact (hit_minus b.active).mp hz (by
        unfold hit
        rw [b.digits _ v.isLt]
        exact (mem_filter.mp hv).2)
    rintro rfl
    exact ⟨mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _, by rw [← b.digits _ u.isLt]; exact hh.1⟩,rfl⟩,
      (containing_iff p R u).mp hi⟩
  rintro ⟨X,hX⟩
  have hh : X ∈ hits (maskPart p w) R := by rw [hX]; simp
  obtain ⟨ha,hb⟩ := mem_hits.mp hh
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  refine ⟨u.val,(containing_iff p R u).mpr hb,?_⟩
  rw [hit,Nat.testBit_and,Bool.and_eq_true,b.digits _ u.isLt]
  refine ⟨(mem_filter.mp hu).2,(hit_all b.active).mpr ?_⟩
  intro i hi
  obtain ⟨hi,he⟩ := List.mem_filter.mp hi
  let v : Fin 30 := ⟨i,List.mem_range.mp (List.mem_filter.mp hi).1⟩
  apply (hit_minus b.active).mpr
  intro hx
  have hV : maskCell p v ∈ hits (maskPart p w) R :=
    mem_hits.mpr ⟨mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by
      rw [← b.digits _ v.isLt]; exact hx⟩,rfl⟩,(containing_iff p R v).mp hi⟩
  rw [hX,mem_singleton] at hV
  change (core p v.val != core p u.val) = true at he
  simp [core_eq,hV] at he

end RankCompetition.NR01.Odd.Ten.Verify
