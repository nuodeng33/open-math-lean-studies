module

public import RA18.SparsePositiveBasis
import Mathlib.Tactic.Linarith

/-! Obstructions exclude nonnegative overlapping coefficient charts
at every tight selection. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Positive
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι} {u : Fin r ≃ I}

theorem swap_gap (h : BasisRows A u) (w : ι → ℝ) (i : Fin r)
    (j : ↥(Iᶜ : Finset ι)) (x : Fin r → ℝ) :
    gap A w (insert j.val (I.erase (u i).val)) x =
      gap A w I x + ((cut A Iᶜ *ᵥ x) j)^2 - (x i)^2 := by
  have hj : j.val ∉ I.erase (u i).val := fun he =>
    mem_compl.mp j.property (mem_of_mem_erase he)
  have he : (cut A Iᶜ *ᵥ x) j = (A *ᵥ x) j.val := rfl
  rw [gap,gap,sum_insert hj,← sum_erase_add _ _ (u i).property,he,h x i]
  ring

theorem BasisRows.exchange (h : BasisRows A u) (hw : ∀ i, 0 < w i)
    (ht : ∑ i, w i < 1) (hi : Wins A w I)
    (hz : ∃ x, x ≠ 0 ∧ gap A w I x = 0) (hs : Spread (cut A Iᶜ)) :
    ∃ i ∈ I, ∃ j ∉ I, ∀ x, x ≠ 0 → 0 < gap A w (insert j (I.erase i)) x := by
  obtain ⟨x,hx,hg⟩ := hz
  rw [← h.energy_eq] at hg
  obtain ⟨i,j,hj⟩ := Positive.exchange hs (fun j => hw j.val)
    (fun y => by rw [h.energy_eq];exact sub_nonneg.mpr (hi _)) hx hg
    ((budget_sum w u).trans_lt ht)
  refine ⟨(u i).val,(u i).property,j.val,mem_compl.mp j.property,fun y hy => ?_⟩
  rw [swap_gap h,← h.energy_eq]
  exact sub_pos.mpr (hj y hy)

theorem no_spread (h : BasisRows A u) (hw : ∀ i, 0 < w i)
    (ht : ∑ i, w i < 1) (hi : Wins A w I) (ho : Obstructed A w) :
    ¬ Spread (cut A Iᶜ) := by
  intro hs
  have hc : I.card = r := (Fintype.card_coe I).symm.trans
    ((Fintype.card_congr u).symm.trans (Fintype.card_fin r))
  obtain ⟨x,hx,hg⟩ := ho I hc
  obtain ⟨i,hi,j,hj,hz⟩ := h.exchange hw ht hi
    ⟨x,hx,le_antisymm hg (sub_nonneg.mpr (hi x))⟩ hs
  have he : (insert j (I.erase i)).card = r := by
    rw [card_insert_of_notMem (fun h => hj (mem_of_mem_erase h)),
      card_erase_of_mem hi,← hc,Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)]
  obtain ⟨y,hy,hl⟩ := ho _ he
  exact (hz y hy).not_ge hl

end RA18.Weight.Positive
