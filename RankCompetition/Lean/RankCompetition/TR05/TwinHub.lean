module

public import RankCompetition.TR05.TwinMotion

/-!
An elementary tiling lemma for rows with a common available column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

def Touch (p q : A × B) := p.1 = q.1 ∨ p.2 = q.2

def Hub (S : Finset (A × B)) (z : B) := ∀ x y, (x,y) ∈ S → (x,z) ∈ S

variable {S : Finset (A × B)} {z : B}

theorem Hub.take (h : Hub S z) (hc : 2 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ Touch p q ∧ Hub ((S.erase p).erase q) z := by
  by_cases he : ∃ x y, (x,y) ∈ S ∧ y ≠ z
  · obtain ⟨x,y,hy,hn⟩ := he
    by_cases ht : ∃ t, (x,t) ∈ S ∧ t ≠ y ∧ t ≠ z
    · obtain ⟨t,ht,h₁,h₂⟩ := ht
      refine ⟨_,hy,_,ht,by simp [Ne.symm h₁],.inl rfl,?_⟩
      intro a b hab
      have hs := (mem_erase.mp (mem_erase.mp hab).2).2
      simp [Ne.symm hn,Ne.symm h₂,h a b hs]
    refine ⟨_,hy,_,h x y hy,by simp [hn],.inl rfl,?_⟩
    intro a b hab
    simp only [mem_erase,Ne,Prod.mk.injEq] at hab
    have ha : a ≠ x := by
      rintro rfl
      exact ht ⟨b,hab.2.2,fun e => hab.2.1 ⟨rfl,e⟩,fun e => hab.1 ⟨rfl,e⟩⟩
    simp [ha,h a b hab.2.2]
  push Not at he
  obtain ⟨⟨a,b⟩,ha,⟨x,y⟩,hx,hn⟩ := one_lt_card.mp hc
  refine ⟨_,ha,_,hx,hn,.inr ((he a b ha).trans (he x y hx).symm),?_⟩
  intro c d hd
  have hz := he c d ((mem_erase.mp (mem_erase.mp hd).2).2)
  rwa [← hz]

end RankCompetition.TR05.Twin
