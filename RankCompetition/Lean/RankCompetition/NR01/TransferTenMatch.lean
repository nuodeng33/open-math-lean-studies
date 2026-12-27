module

public import RankCompetition.NR01.TransferTenMasks
public import RankCompetition.NR01.TransferTenCap

/-! A single nonnegative integer records the selected positions
in the thirty-entry support row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten
open RankCompetition.NR01.Odd.Slice

open CapGeometry

def maskOf {p : Fin 276} (S : Finset (Seat p)) : ℕ :=
  Nine.pack (S.image Fin.val)

lemma maskOf_lt {p : Fin 276} (S : Finset (Seat p)) : maskOf S < 2^30 := by
  apply Nine.pack_small
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  have h : (Nine.row p).length = Nine.maskCount p.val := Nine.row_size p.val p.isLt
  have hj := j.isLt
  rw [Nine.maskCount] at h
  split_ifs at h <;> omega

lemma maskOf_test {p : Fin 276} (S : Finset (Seat p)) (i : Seat p) :
    (maskOf S).testBit i.val = true ↔ i ∈ S := by
  rw [maskOf,Nine.test_pack,Fin.val_injective.mem_finset_image]

lemma small_length (p : Fin 276) (hp : p.val < 139) :
    (Nine.row p).length = 30 := by
  change (Nine.roster[p.val]?.getD []).length = 30
  rw [Nine.row_size _ p.isLt,Nine.maskCount,ite_eq_left hp]

def seatEquiv (p : Fin 276) (hp : p.val < 139) : Seat p ≃ Fin 30 :=
  finCongr (small_length p hp)

lemma maskCell_at {p : Fin 276} (hp : p.val < 139) (i : Seat p) :
    maskCell p.val (seatEquiv p hp i) = baseSet p i := rfl

lemma maskPart_eq {p : Fin 276} (hp : p.val < 139) (S : Finset (Seat p)) :
    maskPart p.val (maskOf S) = cells p S := by
  ext X
  rw [maskPart,cells,mem_image,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := (seatEquiv p hp).surjective i
    exact ⟨j,(maskOf_test S j).mp (mem_filter.mp hi).2,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨seatEquiv p hp i,mem_filter.mpr ⟨mem_univ _,(maskOf_test S i).mpr hi⟩,rfl⟩

lemma maskRest_eq {p : Fin 276} (hp : p.val < 139) (S : Finset (Seat p)) :
    maskRest p.val (maskOf S) = cells p Sᶜ := by
  ext X
  rw [maskRest,cells,mem_image,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := (seatEquiv p hp).surjective i
    exact ⟨j,mem_compl.mpr (mt (maskOf_test S j).mpr (mem_filter.mp hi).2),rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨seatEquiv p hp i,mem_filter.mpr ⟨mem_univ _,mt (maskOf_test S i).mp
    (mem_compl.mp hi)⟩,rfl⟩

lemma maskSets_eq {p : Fin 276} (hp : p.val < 139) (S : Finset (Seat p)) :
    maskSets p.val (maskOf S) = boardSets p S := by
  rw [maskSets,maskPart_eq hp,maskRest_eq hp]
  rfl

theorem capped {W : Submodule ℝ (Fin 10 → ℝ)} {b : Fin 10 → ℝ}
    (hg : Generic W b) (hpos : ∀ i, 0 < b i) (hW : NoRay W) (hd : finrank ℝ W = 5)
    (hn : 39 ≤ Fintype.card (Points W b)) :
    ∃ (π : Equiv.Perm (Fin 10)) (p : Fin 276) (S : Finset (Seat p)),
      (univ.image (fun x : Points W b => (active x.val).image π)) = maskSets p.val (maskOf S) ∧
      Allowed (Fintype.card (Points W b)) p S := by
  obtain ⟨π,p,S,he,hS⟩ := cap hg hpos hW hd hn
  exact ⟨π,p,S,he.trans (maskSets_eq hS.first S).symm,hS⟩

end RankCompetition.NR01.Odd.Ten
