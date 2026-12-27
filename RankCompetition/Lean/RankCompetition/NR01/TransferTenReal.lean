module

public import RankCompetition.NR01.TransferTenCells

/-! The relabeling of a genuine nine-coordinate slice preserves
both the distinctness of its active sets and the exact valence
two at their four-element subsets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10} {R : Deletion W b a}
  {p : Fin 276} (D : R.Roster p)

include D in
lemma full_family :
    family p.val univ = rename D.q (masks R.U R.c) := by
  ext T
  rw [family,rename,mem_image,mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    obtain ⟨j,rfl⟩ := (seatEquiv p D.small).surjective i
    obtain ⟨y,rfl⟩ := D.e.surjective j
    exact ⟨_,mem_masks.mpr ⟨y,rfl⟩,(D.read _).symm⟩
  rintro ⟨X,hX,rfl⟩
  obtain ⟨y,rfl⟩ := mem_masks.mp hX
  exact ⟨seatEquiv p D.small (D.e y),mem_univ _,D.read y⟩

include D in
lemma cell_injective : Function.Injective (maskCell p.val) := by
  intro i j he
  obtain ⟨u,rfl⟩ := (seatEquiv p D.small).surjective i
  obtain ⟨v,rfl⟩ := (seatEquiv p D.small).surjective j
  obtain ⟨x,rfl⟩ := D.e.surjective u
  obtain ⟨y,rfl⟩ := D.e.surjective v
  rw [maskCell_at,maskCell_at,D.read,D.read] at he
  have hxy := active_injective R.U R.c (image_injective D.q.injective he)
  rw [hxy]

include D in
lemma actual_twice {T : Atom} (ht : T.card = 4)
    (hp : 0 < (hits (family p.val univ) T).card) :
    (hits (family p.val univ) T).card = 2 := by
  let U := T.image D.q.symm
  have he : U.image D.q = T := by simp [U,image_image]
  have hu : U.card = 4 := (card_image_of_injective _ D.q.symm.injective).trans ht
  rw [full_family D,← he,rename_hits,rename_card] at hp ⊢
  exact ridge_two R.gen R.ray R.dim hu hp

include D in
lemma actual_board : Board p.val := by
  refine ⟨D.small,cell_injective D,⟨?_,?_⟩,fun T ht h => actual_twice D ht h⟩
  · rw [full_family D]
    intro X hX
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact (card_image_of_injective _ D.q.injective).trans (complete R.gen R.dim Y hY)
  intro T ht
  by_cases hp : 0 < (hits (family p.val univ) T).card
  · exact (actual_twice D ht hp).le
  omega

variable {S : Finset (Seat p)}

lemma converted (hp : p.val < 139) :
    ∃ T : Finset Ix, T.card = S.card ∧ family p.val T = cells p S ∧ Nine.code T = maskOf S := by
  refine ⟨S.image (seatEquiv p hp),card_image_of_injective _ (seatEquiv p hp).injective,?_,?_⟩
  · rw [family,image_image]
    exact image_congr fun j _ => maskCell_at hp j
  rw [Nine.code,maskOf,image_image]
  rfl
end RankCompetition.NR01.Odd.Ten.Fast
