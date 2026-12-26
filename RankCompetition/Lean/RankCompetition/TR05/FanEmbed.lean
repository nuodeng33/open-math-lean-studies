module

public import RankCompetition.TR05.FanAlphabet
public import RankCompetition.TR05.FanSupply

/-!
For a collection of sufficiently large modes one can realize a
separating evaluation code with its distinguished word at the pivot.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Alphabet
variable {t k : ℕ} {w : I → Fin t → K}

theorem Apart.separate (hw : Apart w k) (ht : 2*k+7 ≤ t)
    (u : Fin t ↪ S) (x y z : I) (hy : x ≠ y) (hz : x ≠ z)
    (F : Finset S) (hF : F.card ≤ 6) :
    ∃ j, u j ∉ F ∧ w x j ≠ w y j ∧ w x j ≠ w z j := by
  let G := univ.filter fun j => u j ∈ F
  have hh : G.card ≤ F.card :=
    Finset.card_le_card_of_injOn u (fun _ h => (mem_filter.mp h).2) u.injective.injOn
  let H := univ.filter fun j => w x j = w y j
  let L := univ.filter fun j => w x j = w z j
  have hH : H.card ≤ k := hw _ _ hy
  have hL : L.card ≤ k := hw _ _ hz
  have hl : (G ∪ H ∪ L).card < (univ : Finset (Fin t)).card := by
    have := card_union_le G H
    have := card_union_le (G ∪ H) L
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨i,by simp [G,H,L] at hi;tauto⟩

variable (p : Full n)
  [Fintype K] (o : I) (u : Fin t ↪ S)

theorem install (hw : Apart w k) (ht : 2*k+7 ≤ t)
    (hu : ∀ j, Fintype.card K ≤ n (u j)) :
    ∃ a : I → Cell n S, Code a ∧ a o = origin p S := by
  let b (x : I) := Function.extend u (w x) (fun _ => w x ⟨0,by omega⟩)
  have pick (i : S) : ∃ g : K → Fin (n i), g (b o i) = p i ∧
      (i ∈ Set.range u → Function.Injective g) := by
    by_cases h : i ∈ Set.range u
    · obtain ⟨j,rfl⟩ := h
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card K ≤ Fintype.card (Fin (n (u j))) by simpa using hu j)
      let f := Equiv.swap (e (b o (u j))) (p (u j))
      exact ⟨f ∘ e,by simp [f],fun _ => f.injective.comp e.injective⟩
    exact ⟨fun _ => p i,rfl,fun hi => False.elim (h hi)⟩
  choose g hg gg using pick
  let a (x : I) : Cell n S := fun i => g i (b x i)
  refine ⟨a,?_,funext hg⟩
  intro x y z hy hz F hF
  obtain ⟨j,hj,h₁,h₂⟩ := hw.separate ht u x y z hy hz F hF
  have he (r : I) : b r (u j) = w r j := u.injective.extend_apply _ _ _
  have inj := gg _ ⟨j,rfl⟩
  exact ⟨_,hj,inj.ne (by rwa [he,he] : b x (u j) ≠ b y (u j)),
    inj.ne (by rwa [he,he] : b x (u j) ≠ b z (u j))⟩

end Alphabet

end RankCompetition.TR05.Fan
