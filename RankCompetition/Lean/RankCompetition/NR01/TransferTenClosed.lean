module

public import RankCompetition.NR01.TransferTenBranch
public import RankCompetition.NR01.TransferTenLabels

/-! The parallel cycle marker only counts stars all of whose
cells are present. Every vertex in such a star has the
two possible neighbors within it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {p i : ℕ} {S : Finset Ix} {x : Layer} {A T X : Atom}

lemma Board.neighbor (h : Board p) (hx : X ∈ family p univ) {j : Fin 9} (hj : j ∈ X) :
    ∃ Y ∈ near (family p univ) X, X.erase j ⊆ Y ∧ j ∉ Y := by
  let B := hits (family p univ) (X.erase j)
  have hX : X ∈ B := mem_hits.mpr ⟨hx,erase_subset _ _⟩
  have hc : (X.erase j).card = 4 := by rw [card_erase_of_mem hj,h.uniform.1 _ hx]
  have hb : B.card = 2 := h.twice _ hc (card_pos.mpr ⟨X,hX⟩)
  obtain ⟨Y,hy,hne⟩ := exists_mem_notMem_of_card_lt_card (show ({X} : NineSets).card < B.card by
    rw [card_singleton,hb];decide)
  obtain ⟨hy',hs⟩ := mem_hits.mp hy
  have hh := drop_edge (h.uniform.1 _ hx) (h.uniform.1 _ hy')
    (show X ≠ Y from fun e => hne (mem_singleton.mpr e.symm)) hj hs
  exact ⟨Y,mem_near.mpr ⟨hy',hh.1⟩,hs,hh.2⟩

lemma Board.star_two (h : Board p) (ht : T.card = 3) (hx : X ∈ hits (family p univ) T) :
    (near (hits (family p univ) T) X).card = 2 := by
  obtain ⟨hX,hs⟩ := mem_hits.mp hx
  have he : (X \ T).card = 2 := by
    rw [card_sdiff_of_subset hs,h.uniform.1 _ hX,ht]
  obtain ⟨j,hj,k,hk,hne⟩ := one_lt_card.mp (show 1 < (X \ T).card by omega)
  have ht' {u} (hu : u ∈ X \ T) : T ⊆ X.erase u :=
    fun v hv => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hu).2 (e ▸ hv),hs hv⟩
  obtain ⟨Y,hy,hY,hY'⟩ := h.neighbor hX (mem_sdiff.mp hj).1
  obtain ⟨Z,hz,hZ,_⟩ := h.neighbor hX (mem_sdiff.mp hk).1
  have hne' : Y ≠ Z :=
    fun e => hY' (e.symm ▸ hZ (mem_erase.mpr ⟨hne,(mem_sdiff.mp hj).1⟩))
  exact (star_degree h.uniform ht hx).antisymm
    (one_lt_card.mpr ⟨Y,mem_near.mpr ⟨mem_hits.mpr ⟨(mem_near.mp hy).1,(ht' hj).trans hY⟩,
       (mem_near.mp hy).2⟩,Z,mem_near.mpr ⟨mem_hits.mpr ⟨(mem_near.mp hz).1,(ht' hk).trans hZ⟩,
       (mem_near.mp hz).2⟩,hne'⟩)

namespace At
variable (g : At p x i S)

include g in
theorem closed_covered {a : Ix} (hS : Sound (family p S)) (ha : a ∈ S)
    (hc : onBit (closed (fields p) x a.val) i) : Covered (family p S) (maskCell p a) := by
  obtain ⟨d,hd,he⟩ := on_some.mp hc
  obtain ⟨D,hD,hsub,rfl⟩ := of_pair g.board.small a hd
  rw [cell_code g.board.small,← code_subtract hsub,on_every g.bound] at he
  let T := maskCell p a \ D
  have ht : T.card = 3 := by
    unfold T
    rw [card_sdiff_of_subset hsub,g.board.complete,hD]
  have eq : hits (family p S) T = hits (family p univ) T := by
    refine Subset.antisymm (hits_mono (image_mono _ (subset_univ S)) T) ?_
    intro Y hy
    obtain ⟨hY,hTY⟩ := mem_hits.mp hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp hY
    exact mem_hits.mpr ⟨mem_image_of_mem _ ((g.selected b).mp
      (he _ ((faces_iff g.board.small b).mpr hTY))),hTY⟩
  refine ⟨hits (family p S) T,filter_subset _ _,mem_hits.mpr ⟨mem_image_of_mem _ ha,sdiff_subset⟩,
    hS.star T,?_⟩
  rw [eq]
  exact fun _ h => g.board.star_two ht h

include g in
lemma tip_sound {a : Ix} (hS : Sound (family p S))
    (h : onBit (tip (fields p) x a.val) i) : Tip (family p S) (maskCell p a) := by
  unfold tip at h
  dsimp only at h
  rw [on_and,g.selected,on_or,on_and,g.few_degree a (by decide : 2 ≤ 8),
    g.few_degree a (by decide : 3 ≤ 8)] at h
  rcases h with ⟨ha,hd|⟨hd,hc⟩⟩
  · exact tip_leaf hS.star.connected (mem_image_of_mem _ ha) (by omega)
  exact (g.closed_covered hS ha hc).tip hS.star.connected hS.simple.1 (by omega)

end At
end RankCompetition.NR01.Odd.Ten.Fast
