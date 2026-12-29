module

public import RankCompetition.NR01.GaleEightForms

/-!
# The two endpoints are the only common zeros of a selected spoke
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n m : ℕ} [NeZero n] {p : Pair n m}

namespace Chart

variable (C : Chart p) {a b c : Label m} {i j : Fin n} {U X Y : Face m}

theorem spoke_few (hn : Viable n m) (h : Spoke C.plus C.slope U) :
    (univ.filter (C.Held U)).card ≤ 2 := by
  rcases h with ⟨a,b,hab,he,_,rfl⟩ | ⟨a,b,c,hab,hbc,_,_,_,_,rfl⟩
  · have hh := (C.chord_descends he).few (C.chord_ne hn hab)
    refine le_trans (card_le_card ?_) hh
    intro i hi
    have hi' := (mem_filter.mp hi).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [signal,chord,LinearMap.sub_apply,C.atom_zero hi' (show a ∈ _ by simp),
      C.atom_zero hi' (show b ∈ _ by simp),sub_zero]
  obtain ⟨r,s,_,_,htr⟩ := C.interpolate hab hbc
  have hh := htr.few (C.triple_ne hn hab hbc r s)
  refine le_trans (card_le_card ?_) hh
  intro i hi
  have hi' := (mem_filter.mp hi).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [signal,triple,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,C.atom_zero hi' (show a ∈ _ by simp),
    C.atom_zero hi' (show b ∈ _ by simp),C.atom_zero hi' (show c ∈ _ by simp)]
  simp

theorem held_iff (hn : Viable n m) (h : C.Carries U i) : C.Held U j ↔ j = i ∨ j = i+1 := by
  have hsub : ({i,i+1} : Finset (Fin n)) ⊆ univ.filter (C.Held U) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,h.2.1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,h.2.2⟩))
  have he : ({i,i+1} : Finset (Fin n)) = univ.filter (C.Held U) :=
    eq_of_subset_of_card_le hsub (by
      rw [card_insert_of_notMem (by simpa using (Odd.Cubic.cyclic_step (by have := hn.size; omega) i).1),
        card_singleton]
      exact C.spoke_few hn h.1)
  have hh := Finset.ext_iff.mp he j
  simpa only [mem_insert,mem_singleton,mem_filter,mem_univ,true_and] using hh.symm

theorem unique (hn : Viable n m) (h : C.Carries U i) (h' : C.Carries U j) : i = j := by
  by_contra hne
  have h₁ := (C.held_iff hn h).mp h'.2.1
  have h₂ := (C.held_iff hn h').mp h.2.1
  exact (Odd.Cubic.cyclic_step (by have := hn.size; omega) i).2
    ((h₂.resolve_left hne).trans (congrArg (· + 1) (h₁.resolve_left (Ne.symm hne))))

omit [NeZero n] in
theorem Held.below {C : Chart p} (h : C.Held U i) (hs : X ⊆ U) : C.Held X i :=
  fun k hk => h k (hs hk)

omit [NeZero n] in
theorem Held.union {C : Chart p} (h : C.Held X i) (h' : C.Held Y i) : C.Held (X ∪ Y) i :=
  fun k hk => (mem_union.mp hk).elim (h k) (h' k)

end Chart

end RankCompetition.NR01.Gale.Small
