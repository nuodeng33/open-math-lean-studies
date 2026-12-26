module

public import RankCompetition.NR01.ShadowTwelveWeight

/-!
# Triangle counts and escape at order 108
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

theorem escape_of_triangles (hd : d ≤ 7)
    (ht : r.choose 3 + (d+1) < num W b 3 + r) : Escape W b d := by
  intro U S hu hsu hs
  obtain ⟨T,hst,htu,htc⟩ := exists_subsuperset_card_eq hsu (by omega : S.card ≤ 2)
    (by omega : 2 ≤ U.card)
  by_contra! hn
  let bad := Uᶜ.image fun j => insert j T
  have hinj : Set.InjOn (fun j => insert j T) (↑(Uᶜ) : Set (Fin r)) := by
    intro i hi j _ e
    have h : i ∈ insert j T := by rw [← show insert i T = insert j T from e]; simp
    exact (mem_insert.mp h).resolve_right ((fun h => mem_compl.mp hi (htu h)))
  have hbad : bad.card = r-(d+1) := by
    unfold bad
    rw [card_image_of_injOn hinj,card_compl,Fintype.card_fin,hu]
  have hdis : Disjoint (faces W b 3) bad := by
    apply disjoint_left.mpr
    intro D hD hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx⟩ := (mem_faces.mp hD).2
    exact hn j (mem_compl.mp hj) x ((insert_subset_insert j hst).trans hx)
  have hsub : faces W b 3 ∪ bad ⊆ univ.powersetCard 3 := by
    intro D hD
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rcases mem_union.mp hD with h | h
    · exact (mem_faces.mp h).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [card_insert_of_notMem ((fun h => mem_compl.mp hj (htu h))),htc]
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis,hbad,card_powersetCard,card_univ,Fintype.card_fin] at hle
  unfold num at ht
  omega

variable {Q : Submodule ℝ (Fin 12 → ℝ)} {c : Fin 12 → ℝ}

theorem capacity_108 (hQ : NoRay Q) (hb : ∀ i, 0 < c i)
    (hd : finrank ℝ Q = d) (hw : d = 6 ∨ d = 7)
    (hv : 108 ≤ Fintype.card (Points Q c)) : Capacity Q c d 108 := by
  apply capacity_of_generic hb hd hv
  · exact fun _ hc hle => four_pair hQ hc hd hw hle
  intro y hc hle hpair
  rcases hw with rfl|rfl
  · exact escape_six (by decide) hpair
  apply escape_of_triangles (by decide)
  have he := hc.seven_count hQ hd
  have hz : num Q y 0 = 1 := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Points Q y) by omega)
    have hpos : 0 < num Q y 0 :=
      card_pos.mpr ⟨∅,mem_faces.mpr ⟨rfl,x,empty_subset _⟩⟩
    have h := num_le Q y 0
    rw [Nat.choose_zero_right] at h
    omega
  have hp : num Q y 2 = 66 := by
    have hf : faces Q y 2 = univ.powersetCard 2 := by
      refine Subset.antisymm (fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_faces.mp h).1⟩) ?_
      intro S hs
      have hsize := (mem_powersetCard.mp hs).2
      exact mem_faces.mpr ⟨hsize,hpair S hsize.le⟩
    rw [num,hf,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have h₁ := num_le Q y 1
  rw [Fintype.card_fin,Nat.choose_one_right] at h₁

  rw [show Nat.choose 12 3 = 220 by decide]
  omega

end RankCompetition.NR01.Odd.Cubic
