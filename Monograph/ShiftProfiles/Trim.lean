module

public import ShiftProfiles.Geometric

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {P : Route K} {b r n i N M : ℕ} {v : ℝ} {W : Space K}

lemma trim (valid : P.Valid b n) (hi : i ≤ n) (size : N ≤ i+2) (pn : 0 < N) :
    ∃ M, Rich N M (P.old i) ∧
      finrank K (P.V i) ≤ finrank K ↥(P.V i ⊓ low K M) + N := by
  have card := valid.card hi
  obtain ⟨A,B,part,before⟩ := take_block (show i+2-N ≤ (P.old i).card by omega)
  have asz := part.size
  have bsz : B.card = N := by have := part.rest;omega
  have ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let M := B.min' ne
  have rich : Rich N M (P.old i) := by
    rw [Rich,←bsz]
    exact Finset.card_le_card fun j hj =>
      Finset.mem_filter.mpr ⟨part.right hj,Finset.min'_le B j hj⟩
  have fin := ((history_bound (valid.history hi)).mono
    (show P.V i ⊓ low K M ≤ P.V i from inf_le_left)).finite
  obtain ⟨D,hD,eq⟩ := finite_pivots fin
  have sub : A ⊆ D := by
    intro j hj
    obtain ⟨p,hp,nz,rfl⟩ := (valid.pivots hi j).mp (part.left hj)
    exact (hD _).mpr ⟨p,⟨hp,mem_low.mpr (before _ hj _ (B.min'_mem ne)).le⟩,nz,rfl⟩
  have le := Finset.card_le_card sub
  rw [eq] at le
  refine ⟨M,rich,?_⟩
  rw [history_dim (valid.history hi)]
  omega

lemma score_cap (h : W ≤ low K M) (r : ℕ) : score W r ≤ M := by
  have sub : shift W r ≤ low K (M+r) := (multiply_left h).trans (low_product ..)
  have le : width W r ≤ M+r+1 := ((low_bound K (M+r)).mono sub).le
  have cast : (width W r:ℝ) ≤ (M:ℝ)+r+1 := by exact_mod_cast le
  unfold score
  linarith

theorem trim_wide (valid : P.Valid b n) (hi : i ≤ n) (size : N ≤ i+2) (pn : 0 < N)
    (wide : Wide r (5*N) (P.V i) v) (big : (r:ℝ) < v) :
    ∃ M X, X ≤ P.V i ∧ X ≤ low K M ∧ Rich N M (P.old i) ∧
      r < M ∧ Wide r (4*N) X v := by
  obtain ⟨M,rich,rank⟩ := trim valid hi size pn
  let X := P.V i ⊓ low K M
  have sub : X ≤ P.V i := inf_le_left
  have low : X ≤ low K M := inf_le_right
  have smaller : Wide r (4*N) X v := by
    intro W hw cost
    apply wide W (hw.trans sub)
    unfold X at cost
    omega
  have le := smaller X le_rfl (Nat.le_add_right ..)
  have lt := big.trans_le (le.trans (score_cap low r))
  exact ⟨M,X,sub,low,rich,by exact_mod_cast lt,smaller⟩

end
end MultiplicationBudget.ShiftProfiles
