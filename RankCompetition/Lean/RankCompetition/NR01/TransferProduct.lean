module

public import RankCompetition.NR01.TransferExterior
public import RankCompetition.NR01.TransferTiles

/-! Two independent triangular blocks cost six labels and supply at
most eight visible positions per outside pattern. In particular such
lifts satisfy the conjectured rank bound when the outside pattern has
at most one additional large minimal nonface. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r} {D E : Finset (Fin r)}

theorem FreeTriangles.lower (h : FreeTriangles p D E)
    (hn : 3 ≤ n) (hs : ExteriorSmall p D E) : prediction n ≤ r := by
  obtain ⟨e,he⟩ := p.representatives hn
  have hv : Visible p e := he
  let x := e 0
  choose z hz hz' using fun j => h.extend x (e j)
  let a := (Fintype.equivFinOfCardEq (show Fintype.card D = 3 by rw [Fintype.card_coe,h.left])).symm
  let b := (Fintype.equivFinOfCardEq (show Fintype.card E = 3 by rw [Fintype.card_coe,h.right])).symm
  have h₀ : 6 ≤ r := by simpa [h.six] using card_le_univ (D ∪ E)
  have ht (y) (_ : y ∈ univ.image z) :
      Tile (selected p e) (univ.filter (fun i => z i = y)) := by
    refine ⟨(act p y \ (D ∪ E)) ∪ (D ∪ E),fun i => (a i).val,fun i => (b i).val,?_⟩
    intro i hi
    obtain ⟨k,hk,l,hl,hl'⟩ := h.choose_two (e i)
    obtain ⟨j,hj⟩ := a.surjective ⟨k,hk⟩
    obtain ⟨m,hm⟩ := b.surjective ⟨l,hl⟩
    refine ⟨j,m,?_⟩
    have hy := (mem_filter.mp hi).2
    dsimp only
    rw [← hy,hz' i,hj,hm]
    exact hl'
  apply (hv.masks hn).lower_tiles hn (fun _ j => (e j).property.1.2 _) (hv.matrix hn)
    z ht h₀
  have hw := budget_equivalence.mpr (h.section_bound hn hs x)
  rw [show (r-6)%2 = r%2 by omega] at hw
  have hu : univ.image z ⊆ FreeTriangles.sectionAt p D E x := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hz j
  exact le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (card_le_card hu) 2)) hw

theorem FreeTriangles.further_defects (h : FreeTriangles p D E)
    (hn : 3 ≤ n) (hr : r < prediction n) :
    ∃ T U, T ⊆ (D ∪ E)ᶜ ∧ U ⊆ (D ∪ E)ᶜ ∧ MissingFace p T ∧ MissingFace p U ∧ T ≠ U := by
  have he : ¬ExteriorSmall p D E := fun hs => hr.not_ge (h.lower hn hs)
  unfold ExteriorSmall at he
  push Not at he
  exact he

end RankCompetition.NR01.Transfer
