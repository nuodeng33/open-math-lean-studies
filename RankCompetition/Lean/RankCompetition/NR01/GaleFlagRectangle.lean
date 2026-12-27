module

public import RankCompetition.NR01.GaleMarked

/-!
# A monochromatic rectangle of marked supports has zero minor
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {x y : E} {S S' T T' : Finset (Fin 9)} {k : Fin 9}
variable {n : ℕ} {p : Pair n 9} {a b i j : Fin n}

theorem weight_restrict (hx : support x ⊆ S) (hy : support y ⊆ T)
    (h : S ∩ T ⊆ {k}) : weight x y = x k * y k := by
  rw [weight_apply]
  apply Finset.sum_eq_single_of_mem k (mem_univ _)
  intro l _ hne
  by_contra hn
  have hc := mul_ne_zero_iff.mp hn
  exact hne (mem_singleton.mp (h (mem_inter.mpr
    ⟨hx (mem_support.mpr hc.1),hy (mem_support.mpr hc.2)⟩)))

def SingleRect (S S' T T' : Finset (Fin 9)) : Prop :=
  ∃ k, (S ∪ S') ∩ (T ∪ T') ⊆ {k}

theorem SingleRect.transpose (h : SingleRect S S' T T') : SingleRect T T' S S' := by
  unfold SingleRect at *
  rw [inter_comm]
  exact h

theorem SingleRect.flat (h : SingleRect S S' T T')
    (ha : Labeled p a S) (hb : Labeled p b S')
    (hi : Labeled p.flip i T) (hj : Labeled p.flip j T') :
    Gon.G a i * Gon.G b j = Gon.G b i * Gon.G a j := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨x,_,_,hs,he⟩ := ha
  obtain ⟨x',_,_,hs',he'⟩ := hb
  obtain ⟨y,hy,_,ht,hf⟩ := hi
  obtain ⟨y',hy',_,ht',hf'⟩ := hj
  have hx₁ : support x ⊆ S ∪ S' := hs.trans subset_union_left
  have hx₂ : support x' ⊆ S ∪ S' := hs'.trans subset_union_right
  have hy₁ : support y ⊆ T ∪ T' := ht.trans subset_union_left
  have hy₂ : support y' ⊆ T ∪ T' := ht'.trans subset_union_right
  rw [← mark_product p he hy hf,← mark_product p he' hy' hf',
    ← mark_product p he' hy hf,← mark_product p he hy' hf',
    weight_restrict hx₁ hy₁ hk,weight_restrict hx₂ hy₂ hk,
    weight_restrict hx₂ hy₁ hk,weight_restrict hx₁ hy₂ hk]
  ring


end RankCompetition.NR01.Gale.Flag
