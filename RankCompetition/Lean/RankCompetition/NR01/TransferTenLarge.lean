module

public import RankCompetition.NR01.TransferTenRebuild
public import RankCompetition.NR01.TransferTenCost
public import RankCompetition.NR01.TransferTenWeight
public import RankCompetition.NR01.TransferNineBound

/-! Each facet receives a lower bound from the cost of the
vertices removed in a nine-coordinate normalization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten
namespace CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

namespace Deletion
variable (R : Deletion W b a)

lemma below_nonempty (H : Input W b) (hn : 39 ≤ Fintype.card (Points W b)) :
    R.below.Nonempty := by
  have hf := R.total_count H
  have hc := (R.gen.nine_count R.ray (Fintype.card_fin 9) R.dim).1
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  rw [h,show rim (∅ : Collection (Fin 9)) = ∅ by ext;simp [hits],card_empty] at hf
  omega

theorem facet_estimates (H : Input W b) (hn : 39 ≤ Fintype.card (Points W b)) :
    8 ≤ (lower R.below 1).card ∧ 4 ≤ R.below.card ∧ 14 ≤ (fixedAt W b a).card := by
  have hf := R.total_count H
  have hb := R.rim_balance
  have he := R.rim_count H
  have hc := (R.gen.nine_count R.ray (Fintype.card_fin 9) R.dim).1
  obtain ⟨h₁,h₂,_⟩ := R.swept.bounds (R.below_nonempty H hn)
  have hh := counts H.gen H.ray H.dim hn
  omega

end Deletion
end CapGeometry

open CapGeometry RankCompetition.NR01.Odd.Slice

theorem large {W : Submodule ℝ (Fin 10 → ℝ)} {b : Fin 10 → ℝ}
    (hg : Generic W b) (hpos : ∀ i, 0 < b i) (hW : NoRay W)
    (hd : finrank ℝ W = 5) (hn : 39 ≤ Fintype.card (Points W b)) (a : Fin 10) :
    14 ≤ (univ.filter fun x : Points W b => a ∈ active x.val).card := by
  let H : Input W b := ⟨hg,hpos,hW,hd⟩
  obtain ⟨R⟩ := H.delete a
  exact (R.facet_estimates H hn).2.2

end RankCompetition.NR01.Odd.Ten
