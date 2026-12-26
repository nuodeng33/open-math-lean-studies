module

public import RankCompetition.NR01.TransferNonfaces

/-! Two independent triangular blocks in a coordinate lift.
Independence concerns incidence only, so deformations are allowed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Odd Odd.Gon Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r}
  {D E T U : Finset (Fin r)}

abbrev LiftVertices (p : Pair n r) := Points p.dir p.base

def act (p : Pair n r) (x : LiftVertices p) := active x.val

lemma Together.sub (h : Together p T) (he : U ⊆ T) : Together p U := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,he.trans hx⟩

lemma act_max {x : LiftVertices p} (ht : Together p T) (he : act p x ⊆ T) :
    T ⊆ act p x := by
  obtain ⟨y,hy⟩ := ht
  have hu := x.property.unique y.property.1.1 (he.trans hy)
  unfold act
  rw [hu]
  exact hy

lemma label_present (p : Pair n r) (hn : 3 ≤ n) (i : Fin r) : Together p {i} := by
  obtain ⟨j,hj⟩ := p.u_pos i
  have hv : p.image (p.H j.rev) j = 0 := by
    rw [p.image_H]
    change G j j.rev = 0
    have h := rev_entry j j.rev
    rw [← h,(incident_angles j.rev j.rev).2]
    simp
  have hk := (mul_eq_zero.mp (p.image_vanish (p.h_nn _) hv i)).resolve_left hj.ne'
  obtain ⟨x,hx⟩ := vertex_above (p.H_feasible hn j.rev)
  exact ⟨x,singleton_subset_iff.mpr (hx (mem_active.mpr hk))⟩

structure FreeTriangles (p : Pair n r) (D E : Finset (Fin r)) : Prop where
  left : D.card = 3
  right : E.card = 3
  disjoint : Disjoint D E
  full : ∀ S, Together p S ↔ ¬D ⊆ S ∧ ¬E ⊆ S ∧ Together p (S \ (D ∪ E))

namespace FreeTriangles

def sectionAt (p : Pair n r) (D E : Finset (Fin r)) (x : LiftVertices p) :=
  univ.filter fun y => act p y ∩ (D ∪ E) = act p x ∩ (D ∪ E)

variable (h : FreeTriangles p D E)

include h

lemma six : (D ∪ E).card = 6 := by
  rw [card_union_of_disjoint h.disjoint,h.left,h.right]

lemma change_inside (x : LiftVertices p) (ht : T ⊆ D ∪ E)
    (hd : ¬D ⊆ T) (he : ¬E ⊆ T) :
    Together p (T ∪ (act p x \ (D ∪ E))) := by
  have ht' (i) (hi : i ∈ D ∪ E) : i ∉ act p x \ (D ∪ E) :=
    fun hx => (mem_sdiff.mp hx).2 hi
  apply (h.full _).mpr
  refine ⟨fun hz => hd ?_,fun hz => he ?_, x, ?_⟩
  · exact fun k hk => (mem_union.mp (hz hk)).resolve_right (ht' k (mem_union_left _ hk))
  · exact fun k hk => (mem_union.mp (hz hk)).resolve_right (ht' k (mem_union_right _ hk))
  intro k hk
  obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
  exact (mem_sdiff.mp ((mem_union.mp hk).resolve_left (fun he => hn (ht he)))).1

lemma mix (x y : LiftVertices p) :
    Together p ((act p x ∩ (D ∪ E)) ∪ (act p y \ (D ∪ E))) := by
  obtain ⟨hd,he,_⟩ := (h.full (act p x)).mp ⟨x,Subset.refl _⟩
  exact h.change_inside y inter_subset_right (fun hs => hd (hs.trans inter_subset_left))
    (fun hs => he (hs.trans inter_subset_left))

lemma exterior_max (x : LiftVertices p) (hu : Together p U)
    (hs : U ⊆ (D ∪ E)ᶜ) (ha : act p x \ (D ∪ E) ⊆ U) :
    U = act p x \ (D ∪ E) := by
  obtain ⟨y,hy⟩ := hu
  have hl : U ⊆ act p y \ (D ∪ E) := fun _ hk => mem_sdiff.mpr ⟨hy hk,mem_compl.mp (hs hk)⟩
  have hh : act p x ⊆ ((act p x ∩ (D ∪ E)) ∪ (act p y \ (D ∪ E))) := by
    intro k hk
    by_cases h₀ : k ∈ D ∪ E
    · exact mem_union_left _ (mem_inter.mpr ⟨hk,h₀⟩)
    exact mem_union_right _ (hl (ha (mem_sdiff.mpr ⟨hk,h₀⟩)))
  have hh' := act_max (h.mix x y) hh
  exact Subset.antisymm
    (fun _ hk => mem_sdiff.mpr ⟨hh' (mem_union_right _ (hl hk)),mem_compl.mp (hs hk)⟩) ha

lemma choose_two (x : LiftVertices p) :
    ∃ a ∈ D, ∃ b ∈ E, act p x = ((act p x \ (D ∪ E)) ∪ (D ∪ E)) \ {a,b} := by
  obtain ⟨hd,he,_⟩ := (h.full (act p x)).mp ⟨x,Subset.refl _⟩
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hd
  obtain ⟨b,hb,hb'⟩ := not_subset.mp he
  let T := (D ∪ E) \ {a,b}
  have hd' : ¬D ⊆ T := fun hh => (mem_sdiff.mp (hh ha)).2 (by simp)
  have he' : ¬E ⊆ T := fun hh => (mem_sdiff.mp (hh hb)).2 (by simp)
  have h₀ := h.change_inside x sdiff_subset hd' he'
  have h₁ : act p x ⊆ T ∪ (act p x \ (D ∪ E)) := by
    intro k hk
    by_cases hz : k ∈ D ∪ E
    · refine mem_union_left _ (mem_sdiff.mpr ⟨hz,?_⟩)
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl) <;> contradiction
    exact mem_union_right _ (mem_sdiff.mpr ⟨hk,hz⟩)
  have h₂ := act_max h₀ h₁
  refine ⟨a,ha,b,hb,?_⟩
  ext k
  have h₁ := @h₁ k
  have h₂ := @h₂ k
  simp only [T,mem_union,mem_sdiff,mem_insert,mem_singleton] at h₁ h₂ ⊢
  have h₃ (hk : k ∈ act p x) : ¬(k = a ∨ k = b) := by
    rintro (rfl|rfl) <;> contradiction
  tauto

lemma extend (x y : LiftVertices p) :
    ∃ z ∈ sectionAt p D E x, act p z \ (D ∪ E) = act p y \ (D ∪ E) := by
  obtain ⟨z,hz⟩ := h.mix x y
  have ht := h.exterior_max y (U := act p z \ (D ∪ E))
    ⟨z,sdiff_subset⟩ (fun _ hk => mem_compl.mpr (mem_sdiff.mp hk).2)
    (fun _ hk => mem_sdiff.mpr ⟨hz (mem_union_right _ hk),(mem_sdiff.mp hk).2⟩)
  refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,ht⟩
  have hs : act p x ⊆ (act p z ∩ (D ∪ E)) ∪ (act p x \ (D ∪ E)) := by
    intro k hk
    by_cases h₀ : k ∈ D ∪ E
    · exact mem_union_left _ (mem_inter.mpr
        ⟨hz (mem_union_left _ (mem_inter.mpr ⟨hk,h₀⟩)),h₀⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hk,h₀⟩)
  refine Subset.antisymm ?_ ?_
  · exact fun _ hk => mem_inter.mpr ⟨act_max (h.mix z x) hs (mem_union_left _ hk),
      (mem_inter.mp hk).2⟩
  exact fun _ hk => mem_inter.mpr ⟨hz (mem_union_left _ hk),(mem_inter.mp hk).2⟩

end FreeTriangles
end RankCompetition.NR01.Transfer
