module

public import LogRank.WeightedPower

/-! The correction is global and arbitrary. In particular no bound
on the size of a real replacement entry is used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CorrectionPower

open Weighted ProductGrowth Masking Matrix BinaryGrowth
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    {b l j t : ℕ} {f : X → Y → Bool} {g : X → X → Bool}

theorem rectangular (f : X → Y → Bool) (L : Matrix X Y ℝ)
    (hb : 0 < b) (hl : 1+(bitMatrix f).rank+L.rank ≤ 2^l) (hm : L.rank+1 ≤ b^2*l)
    (hd : defect (bitMatrix f-L)+1 ≤ b^4*l)
    (hj : 4*b*l ≤ 2^j) (hr : (bitMatrix f).rank ≤ 4^(j+t)+1) :
    Computes f (Correlation.bits j t) := by
  let V := 1 ⊔ (columns f ⊔ space L)
  obtain ⟨E,he,hv⟩ := corrected f L
  have ht : dim V ≤ 1+(bitMatrix f).rank+L.rank := by
    rw [add_assoc]
    exact (dim_sup _ _).trans (Nat.add_le_add dim_one ((dim_sup _ _).trans
      (Nat.add_le_add (dim_columns _).le (space_rank _).le)))
  exact structure_protocol (sup_le_sup le_rfl le_sup_left) hv hb (ht.trans hl)
    (by rwa [space_rank]) (by rwa [he]) hj hr

theorem signed_gram {L : Matrix X X ℝ} {a : I → X → ℝ}
    (h : bitMatrix g-L = gram a ∨ L-bitMatrix g = gram a)
    (hb : 0 < b) (hl : 1+(bitMatrix g).rank+L.rank ≤ 2^l)
    (hm : L.rank+1 ≤ b^2*l) (hj : 4*b*l ≤ 2^j) (hr : (bitMatrix g).rank ≤ 4^(j+t)+1) :
    Computes g (Correlation.bits j t) := by
  have he : defect (bitMatrix g-L) = 0 := by
    rcases h with he|he
    · rw [he,defect_gram]
    rw [← defect_neg,neg_sub,he,defect_gram]
  apply rectangular g L hb hl hm _ hj hr
  rw [he]
  exact le_trans (Nat.succ_pos _) (hm.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by decide : 2 ≤ 4))))

theorem inertia [DecidableEq X] (h : (bitMatrix g).IsHermitian)
    (hb : 0 < b) (hl : 1+(bitMatrix g).rank+minority h ≤ 2^l)
    (hm : minority h+1 ≤ b^2*l) (hj : 4*b*l ≤ 2^j)
    (hr : (bitMatrix g).rank ≤ 4^(j+t)+1) : Computes g (Correlation.bits j t) := by
  obtain ⟨L,a,hL,he⟩ := correction h
  exact signed_gram he hb ((Nat.add_le_add_left hL _).trans hl)
    ((Nat.add_le_add_right hL _).trans hm) hj hr

end LogRank.CorrectionPower
