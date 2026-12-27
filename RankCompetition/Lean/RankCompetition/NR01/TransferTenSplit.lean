module

public import RankCompetition.NR01.TransferTenBasic

/-! A smallest separated branch at a low-degree vertex
contains no further separators of degree at most two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

structure Branch (A : NineSets) (X : Atom) (B : NineSets) : Prop where
  center : X ∈ A
  degree : (near A X).card ≤ 2
  sub : B ⊆ A
  away : X ∉ B
  left : B.Nonempty
  right : ∃ Y ∈ A, Y ≠ X ∧ Y ∉ B
  stop : ∀ Y ∈ B, ∀ Z ∈ A, Adj Y Z → Z ≠ X → Z ∈ B

lemma exists_adjacent (h : Connected A) (hB : B ⊆ A) (hl : B.Nonempty) (hx : X ∈ A)
    (hn : X ∉ B) : ∃ Y ∈ B, ∃ Z ∈ A, Z ∉ B ∧ Adj Y Z := by
  by_contra! he
  let f : Atom → ℤ := fun Y => if Y ∈ B then 1 else 0
  have hf : Flat A f := by
    intro Y hy Z hz hYZ
    by_cases hY : Y ∈ B
    · have hZ : Z ∈ B := by_contra fun hn' => he Y hY Z hz hn' hYZ
      simp [f,hY,hZ]
    have hZ : Z ∉ B := fun hZ => he Z hZ Y hy hY hYZ.symm
    simp [f,hY,hZ]
  obtain ⟨Y,hY⟩ := hl
  have hh := h f hf X hx Y (hB hY)
  simp [f,hn,hY] at hh

lemma Branch.flip (h : Branch A X B) : Branch A X (A \ insert X B) := by
  obtain ⟨Y,hy,hne,hn⟩ := h.right
  refine ⟨h.center,h.degree,sdiff_subset,by simp,⟨Y,by simp [hy,hne,hn]⟩,?_,?_⟩
  · obtain ⟨Z,hz⟩ := h.left
    exact ⟨Z,h.sub hz,fun he => h.away (he ▸ hz),by simp [hz]⟩
  intro U hu V hv huv hV
  apply mem_sdiff.mpr
  exact ⟨hv,fun he => (mem_sdiff.mp hu).2 (mem_insert.mpr (.inr (h.stop _ ((mem_insert.mp he).resolve_left hV)
    U (mem_sdiff.mp hu).1 huv.symm (fun e => (mem_sdiff.mp hu).2 (mem_insert.mpr (.inl e))))))⟩

lemma Branch.adjacent (h : Branch A X B) (hc : Connected A) :
    ∃ Y ∈ B, Y ∈ near A X := by
  obtain ⟨Y,hy,Z,hz,hn,he⟩ := exists_adjacent hc h.sub h.left h.center h.away
  have eq : Z = X := by_contra fun hne => hn (h.stop _ hy _ hz he hne)
  exact ⟨Y,hy,mem_near.mpr ⟨h.sub hy,eq ▸ he.symm⟩⟩

lemma branch_of_no_tip (h : X ∈ A) (hd : (near A X).card ≤ 2)
    (hn : ¬ Tip A X) : ∃ B, Branch A X B := by
  have hc : ¬ Connected (A.erase X) := fun hh => hn ⟨h,hd,hh⟩
  unfold Connected at hc
  push Not at hc
  obtain ⟨f,hf,Y,hy,Z,hz,he⟩ := hc
  let B := (A.erase X).filter (fun U => f U = f Y)

  refine ⟨B,h,hd,(filter_subset _ _).trans (erase_subset _ _),by simp [B],
    ⟨Y,mem_filter.mpr ⟨hy,rfl⟩⟩,⟨Z,(mem_erase.mp hz).2,(mem_erase.mp hz).1,
      fun hv => he (mem_filter.mp hv).2.symm⟩,?_⟩
  intro U hu V hv huv hne
  have hv' := mem_erase.mpr ⟨hne,hv⟩
  exact mem_filter.mpr ⟨hv',(hf _ (mem_filter.mp hu).1 _ hv' huv).symm.trans (mem_filter.mp hu).2⟩

def Smallest (A : NineSets) (B : NineSets) :=
  ∀ Y C, Branch A Y C → B.card ≤ C.card

lemma Branch.smaller (h : Branch A X B) (hc : Connected A) (hm : Smallest A B)
    (hy : Y ∈ B) (hY : (near A Y).card ≤ 2) (hn : ¬ Tip A Y) : False := by
  have hne : X ≠ Y := fun e => h.away (e.symm ▸ hy)
  have hex : ∃ C, Branch A Y C ∧ X ∉ C := by
    obtain ⟨C,hC⟩ := branch_of_no_tip (h.sub hy) hY hn
    by_cases hX : X ∈ C
    · exact ⟨_,hC.flip,by simp [hX]⟩
    exact ⟨_,hC,hX⟩
  obtain ⟨C,hC,hX⟩ := hex
  obtain ⟨Z,hz,hZ⟩ := hC.adjacent hc
  have hz' : Z ∈ B := h.stop _ hy _ (hC.sub hz) (mem_near.mp hZ).2 (fun e => hX (e ▸ hz))
  have hh : Branch A Y (B ∩ C) := by
    refine ⟨hC.center,hC.degree,inter_subset_right.trans hC.sub,
      fun hu => hC.away (mem_inter.mp hu).2,⟨Z,mem_inter.mpr ⟨hz',hz⟩⟩,
      ⟨X,h.center,hne,fun hu => h.away (mem_inter.mp hu).1⟩,?_⟩
    intro U hu V hv huv hvn
    have hv' := hC.stop _ (mem_inter.mp hu).2 _ hv huv hvn
    exact mem_inter.mpr ⟨h.stop _ (mem_inter.mp hu).1 _ hv huv (fun e => hX (e ▸ hv')),hv'⟩
  exact (card_lt_card (show B ∩ C ⊂ B from
    ⟨inter_subset_left,fun hs => hC.away (mem_inter.mp (hs hy)).2⟩)).not_ge (hm _ _ hh)

end RankCompetition.NR01.Odd.Ten.Peel
