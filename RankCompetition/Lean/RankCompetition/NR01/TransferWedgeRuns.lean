module

public import RankCompetition.NR01.TransferWedgeGaps

/-! Each return after the first positive run is charged to
a distinct change that needs at least three labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Wedge
open Feedback

variable {n r : ℕ} {f : Fin n → ℝ} {i j : Fin n}

def beginnings (f : Fin n → ℝ) := univ.filter (enters f)

lemma last_positive (hf : ∀ t, 0 ≤ f t) (hi : f i = 0)
    (hj : enters f j) (hp : ∃ y, enters f y ∧ place i y < place i j) :
    ∃ z, leaves f z ∧ place i z < place i j ∧
      ∀ y, enters f y → place i y < place i j → place i y < place i z := by
  let S := univ.filter fun z => 0 < f z ∧ place i z < place i j
  have he (y) (hy : enters f y) (h : place i y < place i j) : after y ∈ S := by
    have hz : after y ≠ i := fun e => hy.2.ne' ((congrArg f e).trans hi)
    have ht : after y ≠ j := fun e => hy.2.ne' ((congrArg f e).trans hj.1)
    refine mem_filter.mpr ⟨mem_univ _,hy.2,?_⟩
    exact lt_of_le_of_ne (by rw [place_after hz];omega) (fun e => ht (place_inj i e))
  obtain ⟨y,hy,hh⟩ := hp
  obtain ⟨z,hz,hm⟩ := S.exists_max_image (place i) ⟨_,he y hy hh⟩
  obtain ⟨hz,ht⟩ := (mem_filter.mp hz).2
  refine ⟨z,⟨hz,?_⟩,ht,?_⟩
  · apply le_antisymm _ (hf _)
    by_contra! h
    have hu := (place_step ht).2
    have hn : place i (after z) ≠ place i j :=
      fun e => h.ne' ((congrArg f (place_inj i e)).trans hj.1)
    have := hm (after z) (mem_filter.mpr ⟨mem_univ _,h,by omega⟩)
    omega
  intro y hy hh
  have := hm _ (he y hy hh)
  rw [(place_step hh).2] at this
  omega

theorem return_count (hf : ∀ t, 0 ≤ f t) (hi : f i = 0)
    {D : Finset (Fin n)} (hc : ∀ z j, leaves f z → enters f j → place i z < place i j →
      z ∈ D ∨ j ∈ D) : (beginnings f).card ≤ D.card+1 := by
  let S := beginnings f
  let P := S.filter fun j => ∃ y, enters f y ∧ place i y < place i j
  have hsub : P ⊆ S := filter_subset _ _
  have hfirst : (S \ P).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    apply place_inj i
    exact le_antisymm (le_of_not_gt fun h => hx' (mem_filter.mpr ⟨hx,y,(mem_filter.mp hy).2,h⟩))
      (le_of_not_gt fun h => hy' (mem_filter.mpr ⟨hy,x,(mem_filter.mp hx).2,h⟩))
  have he (j : P) : ∃ z : D, place i z.val ≤ place i j.val ∧
      ∀ y, enters f y → place i y < place i j.val → place i y < place i z.val := by
    obtain ⟨hj,hp⟩ := mem_filter.mp j.property
    obtain ⟨z,hz,ht,hd⟩ := last_positive hf hi (mem_filter.mp hj).2 hp
    rcases hc z _ hz (mem_filter.mp hj).2 ht with he|he
    · exact ⟨⟨z,he⟩,ht.le,hd⟩
    exact ⟨⟨_,he⟩,le_rfl,fun _ _ h => h⟩
  choose g hg hg' using he
  have hm (x y : P) (h : g x = g y) : place i y.val ≤ place i x.val := by
    apply le_of_not_gt
    intro e
    have ht := hg' y _ (mem_filter.mp (mem_filter.mp x.property).1).2 e
    rw [← h] at ht
    exact ht.not_ge (hg x)
  have hg : Function.Injective g :=
    fun x y h => Subtype.ext (place_inj i (le_antisymm (hm y x h.symm) (hm x y h)))
  have hh : P.card ≤ D.card := by simpa using Fintype.card_le_of_injective _ hg
  have he' := card_sdiff_add_card_eq_card hsub
  change S.card ≤ _
  omega

end RankCompetition.NR01.Transfer.Wedge
