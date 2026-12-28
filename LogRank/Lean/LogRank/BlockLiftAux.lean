module

public import LogRank.BlockBounds
public import LogRank.PanelProtocol

/-! A principal subtable inherits the short cover of the true cells.
Its own rank then controls how much of the original diagonal it can contain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset

theorem patch_cover_size {n m k : ℕ} {I : Type} [Fintype I]
    (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (a : I → Square n) (ha : Function.Injective a)
    (hc : Covers (fun x y => relation B (a x) (a y)) false k) :
    2^(m*m) * Fintype.card I ≤ k * Fintype.card (Square n) := by
  classical
  obtain ⟨L,R,h⟩ := hc
  let D (i : Fin k) := univ.filter fun x : I => x ∈ L i ∧ x ∈ R i
  have hd (i : Fin k) : 2^(m*m) * (D i).card ≤ Fintype.card (Square n) := by
    rw [← card_image_of_injective (D i) ha]
    apply independent_card hn hm (rich_relation B)
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (h u v).mpr ⟨i,(mem_filter.mp hu).2.1,(mem_filter.mp hv).2.2⟩
  have he : univ ⊆ univ.biUnion D := by
    intro x _
    obtain ⟨i,hi,hj⟩ := (h x x).mp (relation_diag B (by omega) (a x))
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi,hj⟩⟩
  have hle : Fintype.card I ≤ ∑ i, (D i).card := by
    rw [← card_univ]
    exact (card_le_card he).trans card_biUnion_le
  apply (Nat.mul_le_mul_left _ hle).trans
  rw [mul_sum]
  apply (sum_le_sum (fun i _ => hd i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem patch_size {n m R : ℕ} {I : Type} [Fintype I]
    (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (a : I → Square n) (ha : Function.Injective a)
    (hr : (bitMatrix (fun x y => relation B (a x) (a y))).rank ≤ R) :
    2^(m*m) * Fintype.card I ≤
      2^((131328*m+2)*height R+2) * Fintype.card (Square n) := by
  have hc := (thin_ones B).pullInputs a a
  rw [show 2052*n = 131328*m by omega] at hc
  have hp := (Panels.one_cover hc).weaken
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (height_mono hr)) 2)
  exact patch_cover_size B hn hm a ha (hp.covers false)

end LogRank.BlockLift
