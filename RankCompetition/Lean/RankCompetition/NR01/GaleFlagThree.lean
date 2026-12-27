module

public import RankCompetition.NR01.GaleFlagMinor

/-!
# Three steps along the ordinary 26-cycle
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace TwentySix

open Gon

variable {a b i j : Fin 26}

def Neighbor (i j : Fin 26) := j = i+1 ∨ i = j+1

theorem neighbors (hne : i ≠ j) (hi : G a i = 0) (hj : G a j = 0) : Neighbor i j := by
  rw [← rev_entry,Cubic.zero_at (by decide)] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact (hne rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  exact (hne rfl).elim

theorem three_forward (a : Fin 26) : Distant a (a+1+1+1) := by
  unfold Distant Apart
  have h₁ : (1:Fin 26).val = 1 := rfl
  have h₁₃ : (13:Fin 26).val = 13 := rfl
  simp only [ne_eq,Fin.ext_iff,Fin.val_add,h₁,h₁₃]
  omega

theorem Distant.symm (h : Distant a b) : Distant b a := by
  refine ⟨⟨h.1.1.symm,h.1.2.2,h.1.2.1⟩,?_⟩
  intro he
  apply h.2
  rw [he,add_assoc,show (13:Fin 26)+13=0 by decide,add_zero]

theorem three_walk (h₁ : Neighbor a b) (h₂ : Neighbor b i) (h₃ : Neighbor i j)
    (h₄ : a ≠ i) (h₅ : b ≠ j) : Distant a j := by
  rcases h₁ with e|e
  · have he := h₂.resolve_right (fun h => h₄ (add_right_cancel (e.symm.trans h)))
    have he' := h₃.resolve_right (fun h => h₅ (add_right_cancel (he.symm.trans h)))
    rw [he',he,e]
    exact three_forward _
  have he := h₂.resolve_left (fun h => h₄ (e.trans h.symm))
  have he' := h₃.resolve_left (fun h => h₅ (he.trans h.symm))
  rw [e,he,he']
  exact (three_forward _).symm

theorem separated_three {f : Fin 26 → Fin 26} (hi : Function.Injective f)
    (hf : ∀ i, Neighbor (f i) (f (i+1))) (a : Fin 26) :
    Distant (f a) (f (a+1+1+1)) :=
  three_walk (hf _) (hf _) (hf _) (hi.ne (Cubic.cyclic_step (by decide) a).2)
    (hi.ne (Cubic.cyclic_step (by decide) (a+1)).2)

theorem skip_minor {f g : Fin 26 → Fin 26} (hf : Function.Injective f)
    (hg : Function.Injective g) (he : ∀ i, G (f i) (g i) = 0)
    (he' : ∀ i, G (f (i+1)) (g i) = 0) (a b : Fin 26) :
    G (f a) (g b) * G (f (a+1+1+1)) (g (b+1+1+1)) ≠
      G (f (a+1+1+1)) (g b) * G (f a) (g (b+1+1+1)) := by
  apply G_ne
  · apply separated_three hf
    intro i
    exact neighbors (hf.ne (Cubic.cyclic_step (by decide) i).1)
      ((Gon.symm _ _).trans (he i)) ((Gon.symm _ _).trans (he' i))
  apply separated_three hg
  intro i
  exact neighbors (hg.ne (Cubic.cyclic_step (by decide) i).1) (he' i) (he (i+1))


end TwentySix

end RankCompetition.NR01.Gale.Flag
