module

public import TensorFrontiers.TR10.Cubic.Normalize.Exit

/-! Removing two consecutive tetrahedra in a wheel leaves an exterior path between the opposite neighbors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ}
    {i j k : α} {f g : κ}

def exterior (p : κ → α → ℂ) (i : α) : κ → κ → Prop :=
  Relation.ReflTransGen (fun f g => p f i = 0 ∧ p g i = 0 ∧ Panel p f g)

omit [Fintype κ] [DecidableEq κ] in
theorem exterior.symm (h : exterior p i f g) : exterior p i g f := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact (Relation.ReflTransGen.single ⟨e.2.1,e.1,e.2.2.symm⟩).trans ih

namespace Wheel
variable (W : Wheel p j k)

omit [DecidableEq κ] in
theorem propagate (P : ↥(edge p j k) → Prop)
    (start : ↥(edge p j k)) (h0 : P start) (he : ∀ t, P t → P (W.prev t)) :
    ∀ t, P t := by
  let A := univ.filter P
  have hu : A.image W.prev = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro u h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,he v (mem_filter.mp hv).2⟩
    rw [Finset.card_image_of_injective _ W.prev.injective]
  have back (t : ↥(edge p j k)) (h : P (W.prev t)) : P t := by
    have hm : W.prev t ∈ A := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [← hu] at hm
    obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp hm
    have hvt := W.prev.injective heq
    rw [← hvt]
    exact (mem_filter.mp hv).2
  have hp (m : ℕ) : P ((W.prev^[m]) W.first) ↔ P W.first := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (Iff.intro (back _) (he _)).trans ih
  obtain ⟨m, hm⟩ := W.cycle start
  have hs := (hp m).mp (hm.symm ▸ h0)
  intro t
  obtain ⟨n, hn⟩ := W.cycle t
  exact hn ▸ (hp n).mpr hs

omit [DecidableEq κ] in
theorem left_cases (t u : ↥(edge p j k)) (h : p u (W.L t) ≠ 0) :
    u.val = t.val ∨ u.val = (W.prev t).val := by
  by_cases e : u.val = t.val
  · exact Or.inl e
  by_cases e' : u.val = (W.prev t).val
  · exact Or.inr e'
  exact False.elim (mul_ne_zero (mul_ne_zero (in_edge u).1 (in_edge u).2) h
    (W.only t _ e e'))

omit [DecidableEq κ] in
theorem bypass_left (E : Exit p i) (ht : Tetra p V)
    (t : ↥(edge p j k)) (hl : W.L t = i) :
    exterior p i (E.next (W.prev t)) (E.next t) := by
  have hf : p t i ≠ 0 := by rw [← hl]; exact in_supp.mp (W.left_info t).1
  have hg : p (W.prev t) i ≠ 0 := by
    rw [← hl]
    exact in_supp.mp (Finset.mem_inter.mp (W.shared t)).2
  let P (u : ↥(edge p j k)) := p u i ≠ 0 ∨ exterior p i (E.next (W.prev t)) u
  have all : ∀ u, P u := by
    refine W.propagate P t (.inl hf) ?_
    intro u hu
    by_cases hn : p (W.prev u) i ≠ 0
    · exact .inl hn
    have ho := not_not.mp hn
    right
    rcases hu with hu | hu
    · rcases W.left_cases t u (by rwa [hl]) with e|e
      · have h' : u = t := Subtype.ext e
        exact (hg (h' ▸ ho)).elim
      have he : E.next (W.prev t) = (W.prev u).val :=
        E.unique _ _ hg (e ▸ W.panel u) ho
      rw [he]
      exact .refl
    by_cases h' : p u i = 0
    · exact Relation.ReflTransGen.tail hu ⟨h',ho,W.panel u⟩
    rcases W.left_cases t u (by rwa [hl]) with e|e
    · have h'' : u = t := Subtype.ext e
      exact (hg (h'' ▸ ho)).elim
    have he : E.next (W.prev t) = (W.prev u).val :=
      E.unique _ _ hg (e ▸ W.panel u) ho
    rw [he]
    exact .refl
  have hj : j ≠ i := by rw [← hl]; exact (W.left_info t).2.1.symm
  have hk : k ≠ i := by rw [← hl]; exact (W.left_info t).2.2.symm
  have he : E.next t ∈ edge p j k := by
    exact mem_filter.mpr ⟨mem_univ _, Panel.keep ht (E.leaves _ hf) hf (E.off _) hj (in_edge t).1,
      Panel.keep ht (E.leaves _ hf) hf (E.off _) hk (in_edge t).2⟩
  exact (all ⟨_,he⟩).resolve_left (not_not.mpr (E.off _))

include W in
omit [DecidableEq κ] in
theorem bypass (E : Exit p i) (ht : Tetra p V)
    (u v : ↥(edge p j k)) (hu : p u i ≠ 0) (hv : p v i ≠ 0)
    (hji : j ≠ i) (hki : k ≠ i) :
    exterior p i (E.next u) (E.next v) := by
  have hmem : i ∈ supp (p u) \ ({j,k} : Finset α) :=
    mem_sdiff.mpr ⟨in_supp.mpr hu, by simp [Ne.symm hji, Ne.symm hki]⟩
  rw [W.other] at hmem
  rcases Finset.mem_insert.mp hmem with he|he
  · rcases W.left_cases u v (by rwa [← he]) with hvu|hv'
    · rw [hvu]; exact .refl
    rw [hv']
    exact (W.bypass_left E ht u he.symm).symm
  have he' : W.L (W.prev.symm u) = i := by
    rw [← W.next, W.prev.apply_symm_apply]
    exact (Finset.mem_singleton.mp he).symm
  rcases W.left_cases (W.prev.symm u) v (by rwa [he']) with hv'|hvu
  · rw [hv']
    have hh := W.bypass_left E ht (W.prev.symm u) he'
    rwa [W.prev.apply_symm_apply] at hh
  rw [W.prev.apply_symm_apply] at hvu
  rw [hvu]
  exact .refl

end Wheel

end TensorFrontiers.TR10.Cubic.Normalize
