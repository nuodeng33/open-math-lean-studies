module

public import RankCompetition.NR01.TransferThirtyModel

/-! At any one position there is a triple of labels held
in common with at least two neighboring positions. Retain
all positions containing that triple and all opposite
positions avoiding it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

def common (A : Side) (E : Finset Label) :=
  univ.filter fun i => E ⊆ A.mask i

def away (A : Side) (E : Finset Label) :=
  univ.filter fun i => Disjoint E (A.mask i)

variable {F : System} {A : Side} {E : Finset Label} {i j : Site} {l : Label}

lemma mem_common : i ∈ common A E ↔ E ⊆ A.mask i := by simp [common]

lemma mem_away : i ∈ away A E ↔ Disjoint E (A.mask i) := by simp [away]

structure Block (F : System) where
  base : Finset Label
  size : base.card = 3
  origin : 0 ∈ common F.X base
  many : 3 ≤ (common F.X base).card

lemma Side.neighbor_data (A : Side) (i : Site) :
    ∃ u : Label → Site, ∃ v : Label → Label, ∀ l ∉ A.mask i,
      A.Step i (u l) l ∧ v l ∈ A.mask i ∧ v l ∉ A.mask (u l) ∧
        (A.mask i).erase (v l) ⊆ A.mask (u l) := by
  have hh (l) (hl : l ∉ A.mask i) : ∃ j m, A.Step i j l ∧ m ∈ A.mask i ∧ m ∉ A.mask j ∧
      (A.mask i).erase m ⊆ A.mask j := by
    obtain ⟨j,hj⟩ := A.next hl
    obtain ⟨m,hm,hm'⟩ := hj.diff
    exact ⟨j,m,hj,hm,hm',fun k hk => (mem_insert.mp
      ((hj.reverse hm hm').2.2 (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1⟩
  choose! u v h using hh
  exact ⟨u,v,h⟩

theorem System.block (F : System) : Nonempty (Block F) := by
  let S := F.X.mask 0
  have hc : S.card = 4 := F.X.size _
  obtain ⟨u,v,h⟩ := F.X.neighbor_data 0
  have ht : S.card < Sᶜ.card := by rw [card_compl,Fintype.card_fin,hc]; decide
  obtain ⟨l,hl,m,hm,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := v) ht
    (fun k hk => (h k (mem_compl.mp hk)).2.1)
  obtain ⟨ha,ha',_,hs⟩ := h l (mem_compl.mp hl)
  obtain ⟨hb,_,_,hs'⟩ := h m (mem_compl.mp hm)
  have hu : u l ≠ u m := fun e => hne ((mem_insert.mp
    (hb.2.2 (e ▸ ha.2.1))).resolve_right ha.1)
  let E := S.erase (v l)
  have h₁ : E.card = 3 := by unfold E S;rw [card_erase_of_mem ha',F.X.size]
  have h₂ : 0 ∈ common F.X E := mem_common.mpr (erase_subset _ _)
  have h₃ : u l ∈ common F.X E := mem_common.mpr hs
  have h₄ : u m ∈ common F.X E := mem_common.mpr (by unfold E;rw [he];exact hs')
  have hn : ({0,u l,u m} : Finset Site) ⊆ common F.X E :=
    insert_subset h₂ (insert_subset h₃ (singleton_subset_iff.mpr h₄))
  have hh := card_le_card hn
  rw [show ({0,u l,u m} : Finset Site).card = 3 from
    card_eq_three.mpr ⟨_,_,_,ha.ne,hb.ne,hu,rfl⟩] at hh
  exact ⟨⟨E,h₁,h₂,hh⟩⟩

end RankCompetition.NR01.Odd.Thirty
