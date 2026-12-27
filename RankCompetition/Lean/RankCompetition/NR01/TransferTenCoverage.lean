module

public import RankCompetition.NR01.TransferTenAccept

/-! Conditional interface between the verified numerical rows
and an arbitrary real slice in ten labels. The only remaining
premise is verification of the specified finite table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten
open RankCompetition.NR01.Odd.Slice

open CapGeometry

private theorem realized_cap {W : Submodule ℝ (Fin 10 → ℝ)} {b : Fin 10 → ℝ}
    (hg : Generic W b) (hpos : ∀ i, 0 < b i) (hW : NoRay W) (hd : finrank ℝ W = 5)
    (hn : 39 ≤ Fintype.card (Points W b)) :
    ∃ (π : Equiv.Perm (Fin 10)) (p : Fin 276) (S : Finset (Seat p)),
      (univ.image (fun x : Points W b => (active x.val).image π)) = boardSets p S ∧
      Fast.Board p.val ∧ Allowed (Fintype.card (Points W b)) p S := by
  let H : Input W b := ⟨hg,hpos,hW,hd⟩
  obtain ⟨a,ha⟩ := H.choose hn
  obtain ⟨R⟩ := H.delete a
  obtain ⟨hN,hS,hc⟩ := R.sharp H ha
  obtain ⟨p,⟨D⟩⟩ := R.roster hN
  have he := D.reconstruction H
  have hft : frequency (boardSets p D.removed) (Fin.last 9) = (fixedAt W b a).card := by
    rw [← he,← augment_at a D.q]
    exact encode_frequency _ _
  refine ⟨_,p,D.removed,he,Fast.actual_board D,D.small,?_,?_,?_,?_,?_⟩
  · rw [D.below_eq]
    exact hS.rename D.q
  · rw [D.removed_card]
    exact (R.facet_estimates H hn).2.1
  · rw [D.removed_card,D.below_eq,rename_lower,rename_card]
    omega
  · rw [D.removed_card,hft]
    omega
  intro hF i
  obtain ⟨j,rfl⟩ := (augment a D.q).surjective i
  rw [hft,← he,encode_frequency]
  exact ha.least hF j

theorem candidates_of_certified (hc : ∀ p : ℕ, p < 139 → Fast.Certified p)
    {W : Submodule ℝ (Fin 10 → ℝ)} {b : Fin 10 → ℝ}
    (hg : Generic W b) (hpos : ∀ i, 0 < b i) (hW : NoRay W) (hd : finrank ℝ W = 5)
    (hn : 39 ≤ Fintype.card (Points W b)) :
    ∃ (π : Equiv.Perm (Fin 10)) (p w : ℕ),
      p < 139 ∧ w ∈ candidates p (Fintype.card (Points W b)) ∧
      (univ.image (fun x : Points W b => (active x.val).image π)) = maskSets p w := by
  obtain ⟨π,p,S,he,hp,ha⟩ := realized_cap hg hpos hW hd hn
  exact ⟨π,p.val,maskOf S,ha.first,Fast.certified_cap (hc _ ha.first) hp ha,
    he.trans (maskSets_eq ha.first S).symm⟩

end RankCompetition.NR01.Odd.Ten
