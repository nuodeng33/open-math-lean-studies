module

public import LogRank.PackedTable

/-! When the maximizer has small error or small rank it supplies
a sparse edit witness. Otherwise it certifies all tests at once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {R H : ℕ}

theorem alternative (hr : 2 ≤ (bitMatrix f).rank) (hf : (bitMatrix f).rank ≤ R)
    (hH : height R ≤ H) :
    Sparse.Witness f (total R H) 1 2 ∨
      ∃ (S : Finset X) (T : Finset Y), Packed (block f S T) H := by
  have ht := (height_pos _).trans_le hH
  have hy := Matrix.rank_le_card_width (bitMatrix f)
  have hx := Matrix.rank_le_card_height (bitMatrix f)
  let _ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let _ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
  have hp : 0 < R := by omega
  have hε : 0 < floorRate R := by unfold floorRate; positivity
  obtain ⟨S,T,b,hS,hT,hm⟩ := maximize f hε (trial H) H (hardExponent H)
  have ha := hm.large hS hT hp hf
  have h₁ := SignTest.side Fintype.card_pos ha (card_le_univ _)
  have h₂ := SignTest.side Fintype.card_pos
    (show Fintype.card Y*Fintype.card X ≤ 2^total R H * (T.card*S.card) by
      rwa [Nat.mul_comm (Fintype.card Y),Nat.mul_comm T.card]) (card_le_univ _)
  let g := block f S T
  let _ := hS.to_subtype
  let _ := hT.to_subtype
  by_cases hs : 2 ≤ (bitMatrix g).rank
  case neg =>
    left
    exact ⟨S,T,h₁,h₂,bitMatrix g,by omega,by simp [g,nnz]⟩
  by_cases he : 2*floorRate R ≤ rate g b univ univ
  · have hg : height (bitMatrix g).rank ≤ H := (height_mono
      ((rank_pullInputs f (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).trans hf)).trans hH
    have ht' : floorRate R ≤ 1/2 := by
      rw [floorRate,← one_div]
      have : (1:ℝ) ≤ R := by exact_mod_cast hp
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hc := hm.inner.cal (K := 256*H) (p := order H) hε (trials ht).1 ht' he
    exact Or.inr ⟨S,T,packed hs hg (hm.inner.stable hε) hc⟩
  left
  have hl := rank_target S T b
  refine ⟨S,T,h₁,h₂,target S T b,by omega,?_⟩
  have hz := to_sparse (f := f) (b := b) hp hS hT
    ((full_rate (f := f) (S := S) (T := T) (b := b)).symm.le.trans (le_of_not_ge he))
  rw [SparsePhase.SparseAt,SparsePhase.count_inside,Fintype.card_coe,Fintype.card_coe] at hz
  rw [one_mul]
  exact (Nat.mul_le_mul_right _ (show (bitMatrix f).rank ≤ 2*R by omega)).trans hz

end LogRank.Correlation
