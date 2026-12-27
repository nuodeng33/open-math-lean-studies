module

public import RankCompetition.NR01.TransferNineDuo
public import RankCompetition.NR01.TransferNineRosterRows

/-! The geometric vertices can be identified directly with
row positions in the finite reference list. The induced
labeling is common to both sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

def row (i : Fin 276) : List ℕ := roster[i.val]?.getD []

lemma row_mem (i : Fin 276) : row i ∈ roster := by
  have hi : i.val < roster.length := by rw [roster_length];exact i.isLt
  rw [row,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi

lemma exists_row {A : List ℕ} (ha : A ∈ roster) : ∃ i : Fin 276, row i = A := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
  refine ⟨⟨i,by rwa [roster_length] at hi⟩,?_⟩
  change roster[i]?.getD [] = A
  rw [List.getElem?_eq_getElem hi,Option.getD_some,he]

variable {W U : Submodule ℝ Vector} {b c : Vector} {p q : Equiv.Perm Label} {A : List ℕ}

theorem Represents.index (h : Represents W b p A) (ha : A ∈ roster) :
    ∃ f : Points W b ≃ Fin A.length, ∀ x, A.get (f x) = supportCode p x := by
  have he : A.toFinset = univ.image (supportCode (W := W) (b := b) p) := by
    ext i
    simp [h i]
  have hc := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup (roster_unique ha),
    card_image_of_injective _ (support_inj p),card_univ] at hc
  have hget (x : Points W b) : ∃ i, A.get i = supportCode p x :=
    List.mem_iff_get.mp ((h _).mpr ⟨x,rfl⟩)
  choose f hf using hget
  have hi : Function.Injective f := by
    intro x y hxy
    exact support_inj p (by rw [← hf x,← hf y,hxy])
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rw [Fintype.card_fin,hc]⟩
  exact ⟨Equiv.ofBijective f hb,hf⟩

theorem generic_index (hg : Generic W b) (hr : NoRay W) (hd : finrank ℝ W = 5)
    (hc : 25 ≤ Fintype.card (Points W b)) :
    ∃ (p : Equiv.Perm Label) (i : Fin 276) (f : Points W b ≃ Fin (row i).length),
      Fintype.card (Points W b) = maskCount i.val ∧
      ∀ x, (row i).get (f x) = supportCode p x := by
  obtain ⟨p,A,ha,he⟩ := generic_relabel hg hr hd hc
  obtain ⟨i,rfl⟩ := exists_row ha
  obtain ⟨f,hf⟩ := Represents.index (W := W) (b := b) (p := p) he ha
  exact ⟨p,i,f,(Fintype.card_congr f).trans ((Fintype.card_fin _).trans (row_size _ i.isLt)),hf⟩

theorem pair_index (hg : Generic W b) (hr : NoRay W) (hd : finrank ℝ W = 5)
    (hc : 25 ≤ Fintype.card (Points W b))
    (hg' : Generic U c) (hr' : NoRay U) (hd' : finrank ℝ U = 5)
    (hc' : 25 ≤ Fintype.card (Points U c)) :
    ∃ (p q : Equiv.Perm Label) (i j : Fin 276)
      (f : Points W b ≃ Fin (row i).length) (g : Points U c ≃ Fin (row j).length),
      Fintype.card (Points W b) = maskCount i.val ∧
      Fintype.card (Points U c) = maskCount j.val ∧
      (∀ x, (row i).get (f x) = supportCode p x) ∧
      (∀ y, rearrange (action q) ((row j).get (g y)) = supportCode p y) := by
  obtain ⟨p,i,f,hf,hx⟩ := generic_index hg hr hd hc
  obtain ⟨q,j,g,hg,hy⟩ := generic_index hg' hr' hd' hc'
  exact ⟨p,q.symm.trans p,i,j,f,g,hf,hg,hx,fun y => by rw [hy,support_move]⟩

end RankCompetition.NR01.Odd.Nine
