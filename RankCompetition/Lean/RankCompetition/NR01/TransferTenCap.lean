module

public import RankCompetition.NR01.TransferTenExtension
public import RankCompetition.NR01.TransferTenSharp

/-! Every generic ten-label five-dimensional slice with at least
39 vertices has a representation from one of the first 139
nine-label lists by removing a prefix and inserting its
four-label boundary together with the cutting label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten
open RankCompetition.NR01.Odd.Slice

open CapGeometry

structure Allowed (F : ℕ) (p : Fin 276) (S : Finset (Seat p)) : Prop where
  first : p.val < 139
  steps : Narrow (cells p S)
  size : 4 ≤ S.card
  counts : (F = 40 ∧ S.card ≤ 10 ∧ (lower (cells p S) 1).card = 8) ∨
    (F = 42 ∧ S.card ≤ 9 ∧ (lower (cells p S) 1).card = 9)
  form : frequency (boardSets p S) (Fin.last 9) + 30 = F + S.card
  least : F = 42 → ∀ i, frequency (boardSets p S) (Fin.last 9) ≤ frequency (boardSets p S) i

theorem cap {W : Submodule ℝ (Fin 10 → ℝ)} {b : Fin 10 → ℝ}
    (hg : Generic W b) (hpos : ∀ i, 0 < b i) (hW : NoRay W) (hd : finrank ℝ W = 5)
    (hn : 39 ≤ Fintype.card (Points W b)) :
    ∃ (π : Equiv.Perm (Fin 10)) (p : Fin 276) (S : Finset (Seat p)),
      (univ.image (fun x : Points W b => (active x.val).image π)) = boardSets p S ∧
      Allowed (Fintype.card (Points W b)) p S := by
  let H : Input W b := ⟨hg,hpos,hW,hd⟩
  obtain ⟨a,ha⟩ := H.choose hn
  obtain ⟨R⟩ := H.delete a
  obtain ⟨hN,hS,hc⟩ := R.sharp H ha
  obtain ⟨p,⟨D⟩⟩ := R.roster hN
  have he := D.reconstruction H
  have hft : frequency (boardSets p D.removed) (Fin.last 9) = (fixedAt W b a).card := by
    rw [← he,← augment_at a D.q]
    exact encode_frequency _ _
  refine ⟨_,p,D.removed,he,D.small,?_,?_,?_,?_,?_⟩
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

end RankCompetition.NR01.Odd.Ten
