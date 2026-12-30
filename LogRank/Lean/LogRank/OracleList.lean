module

public import LogRank.OraclePairs

/-! Before choosing the basis, each auxiliary label can account for
at most one Boolean target in the entire affine row space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oracle

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals
variable {X Y I J : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {P : (Fin r → Bool) → I} {C : I → Y → Bool}
variable {g : Y → Bool} {D : Finset (Finset Y)}

variable [Fintype Y]

def candidates (f : X → Y → Bool) (C : I → Y → Bool) :=
  univ.filter fun g => affine f g ∧ ∃ i, Glide.Close (bitMatrix f).rank g (C i)

theorem mem_candidates : g ∈ candidates f C ↔ affine f g ∧
    ∃ i, Glide.Close (bitMatrix f).rank g (C i) := by simp [candidates]

theorem list_bound [Fintype X] [Fintype I] (hc : Stable f 1 a) (ha : 0 < a)
    (hr : 64 ≤ (bitMatrix f).rank) (C : I → Y → Bool) :
    (candidates f C).card ≤ Fintype.card I := by
  have hh (z : ↥(candidates f C)) := (mem_candidates.mp z.property).2
  choose j hj using hh
  have hi : Function.Injective j := by
    intro u v he
    have hu := hj u
    rw [he] at hu
    exact Subtype.ext (Glide.unique hc ha hr (mem_candidates.mp u.property).1
      (mem_candidates.mp v.property).1 hu (hj v))
  simpa using Fintype.card_le_of_injective j hi

def poles (f : X → Y → Bool) (l : Fin r ↪ X) :=
  univ.image (fun p : Fin r × Bool => if p.2 then f (l p.1) else fun y => !(f (l p.1) y))

theorem pole_count (f : X → Y → Bool) (l : Fin r ↪ X) :
    (poles f l).card ≤ 2*r := by
  apply card_image_le.trans
  simp [mul_comm]

theorem found (h : ReadsOne f l g) : g ∈ poles f l := by
  obtain ⟨i,hi⟩ := h
  rcases hi with rfl | rfl
  · exact mem_image.mpr ⟨(i,true),mem_univ _,rfl⟩
  exact mem_image.mpr ⟨(i,false),mem_univ _,rfl⟩

theorem clean [Fintype X] (hc : Stable f 1 a) (ha : 0 < a)
    (hr : 64 ≤ (bitMatrix f).rank) (hc' : ∀ i, affine f (C i))
    (hg : g ∈ candidates f C) : ∃ i, g = C i := by
  obtain ⟨hg',i,hi⟩ := (mem_filter.mp hg).2
  exact ⟨i,Glide.correct hc ha hr hg' (hc' i) hi⟩

end LogRank.Oracle
