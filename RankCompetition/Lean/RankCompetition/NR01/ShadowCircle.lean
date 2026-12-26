module

public import RankCompetition.NR01.ShadowSpread
public import RankCompetition.NR01.ShadowRoots

/-!
# The projected sides lift to edges with one exceptional vertex
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd

variable {n : ℕ}
namespace Slice
variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

def Circular (M : Picture n W b) : Prop := ∀ x ∈ M.marks,
  ∃ y ∈ M.marks, Linked x y ∧ M.proj y.val = Gon.spin n * M.proj x.val

theorem Circular.edge {M : Picture n W b} (h : Circular M) {x y : Points W b}
    (hx : x ∈ M.marks) (hy : y ∈ M.marks)
    (he : M.proj y.val = Gon.spin n * M.proj x.val) : Linked x y := by
  obtain ⟨v,hv,hl,hp⟩ := h x hx
  exact M.inj _ hv _ hy (hp.trans he.symm) ▸ hl

theorem FiveSlice.exception (F : FiveSlice W b) (M : Picture n W b) (hn : 41 ≤ n) :
    ∃ z : Points W b, ∀ v, v ≠ z → v ∈ M.marks := by
  by_cases hh : ∀ v, v ∈ M.marks
  · obtain ⟨z,_⟩ := F.full.cover ∅ (by simp)
    exact ⟨z,fun v _ => hh v⟩
  push Not at hh
  obtain ⟨z,hz⟩ := hh
  refine ⟨z,?_⟩
  intro v hne
  by_contra h
  have hsub : ({v,z} : Finset (Points W b)) ⊆ M.marksᶜ :=
    insert_subset (mem_compl.mpr h) (singleton_subset_iff.mpr (mem_compl.mpr hz))
  have he := card_le_card hsub
  rw [card_compl,F.full.size,M.count,
    show ({v,z} : Finset (Points W b)).card = 2 by simp [hne]] at he
  omega

theorem FiveSlice.two_marked (F : FiveSlice W b) (M : Picture n W b) (hn : 41 ≤ n)
    {x y : Points W b} (hxy : x ≠ y) {S : Finset I}
    (h : ∀ v ∈ M.marks, S ⊆ active v.val → v = x ∨ v = y)
    (hx : S ⊆ active x.val) (hy : S ⊆ active y.val) : Linked x y := by
  obtain ⟨z,hz⟩ := F.exception M hn
  by_contra hno
  have same (k : I) (hk : k ∈ active x.val) (hky : k ∉ active y.val) : F.next x k = z := by
    by_contra hne
    have hv : S ⊆ active (F.next x k).val :=
      fun _ hl => F.keeps hk (hx hl) fun e => hky (e ▸ hy hl)
    rcases h _ (hz _ hne) hv with e|e
    · exact (F.linked hk).ne e.symm
    · exact hno (e ▸ F.linked hk)
  have hex : ∃ k ∈ active x.val, k ∉ active y.val := by
    by_contra! hh
    exact hxy (Subtype.ext (x.property.unique y.property.1.1 fun k => hh k))
  obtain ⟨k,hk,hky⟩ := hex
  apply hno
  refine ⟨k,hk,hky,?_⟩
  intro l hl ne
  by_contra hn'
  exact ne (F.next_inj x hl hk ((same l hl hn').trans (same k hk hky).symm))

end Slice

namespace Pair
open Slice
variable [NeZero n]

theorem circular_picture (p : Pair n 10) (F : FiveSlice p.dir p.base) (hn : 41 ≤ n) :
    ∃ M : Picture n p.dir p.base, Circular M := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨e,he⟩ := p.representatives h3
  let M : Picture n p.dir p.base := {
    space := p.space
    mass := p.mass
    proj := p.project
    dir := p.dir_iff
    mem := fun v => ((p.normalized h3 _).mp v.property.1.1).1
    norm := fun v => ((p.normalized h3 _).mp v.property.1.1).2
    marks := univ.image e
    count := by rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin]
    root := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      rw [he,Gon.is_root]
    inj := by
      intro x hx y hy eq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rw [he,he] at eq
      exact congrArg e (Gon.root_inj n eq)
  }
  have im (j : Fin n) : p.image (e j).val = Gon.column j := by
    obtain ⟨hv,hm⟩ := (p.normalized h3 _).mp (e j).property.1.1
    change Gon.mass n (p.image (e j).val) = 1 at hm
    have hpr : Gon.point n (p.image (e j).val) = Gon.root j := he j
    ext i
    rw [Gon.coordinates h3 (p.image_mem hv) i,Gon.coordinates h3 (Gon.column_mem j) i,
      hm,hpr,Gon.mass_column h3,Gon.point_column h3]
  have face (i j : Fin n) : p.rowLabels i ⊆ active (e j).val ↔
      j = i ∨ j = succIndex i := by
    have hi : p.image (e j).val i.rev = slack n i j := by
      rw [im,Gon.column,← Gon.rev_entry,Fin.rev_rev]
    rw [← incident_iff,← zero_iff h3,← hi]
    constructor
    · intro h
      rw [image_apply]
      apply sum_eq_zero
      intro k _
      by_cases hk : p.U i.rev k = 0
      · exact mul_eq_zero_of_left hk _
      exact mul_eq_zero_of_right _ (mem_active.mp (h (mem_filter.mpr ⟨mem_univ _,hk⟩)))
    · intro hh k hk
      exact mem_active.mpr ((mul_eq_zero.mp
        (p.image_vanish (e j).property.1.2 hh k)).resolve_left (mem_filter.mp hk).2)
  refine ⟨M,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  refine ⟨e (succIndex i),mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_,?_⟩
  · have ne : e i ≠ e (succIndex i) := fun h => succIndex_ne h3 i (e.injective h).symm
    refine F.two_marked M hn ne ?_ ((face i i).mpr (Or.inl rfl)) ((face i _).mpr (Or.inr rfl))
    intro v hv h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact ((face i j).mp h).imp (congrArg e) (congrArg e)
  change p.project (e (succIndex i)).val = Gon.spin n * p.project (e i).val
  rw [he,he,Gon.spin_step]

end Pair
end RankCompetition.NR01.Odd
