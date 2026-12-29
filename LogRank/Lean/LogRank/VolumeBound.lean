module

public import LogRank.VolumeAccess

/-! Charge the chosen submatrix, then transmit on its exact factorization. The submatrix may depend on both input sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open Subtable
variable [Fintype X] [Fintype Y] {g : X → Y → Bool} {L : ℝ} {p v : ℕ}

omit [Fintype X] in
theorem access_piece (h : Access g q L) (hc : 0 < L)
    (hw : Blend.Room p k v b) (hr : (commMatrix g).rank+1 ≤ b^p)
    (he : 2*L ≤ (b:ℝ)^k) : Each g (q+1+b^8500+1) := by
  intro I J _ _ _ _ l e
  let s := fun i j => g (l i) (e j)
  obtain ⟨A,B,ha,hb,hh⟩ := h l e
  have hx := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le ha))
  have hy := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hb))
  obtain ⟨U,V,hu,hv,hp⟩ := shrink (g := s) hc hx hy hh
  refine ⟨U,V,q+1,b^8500,?_,?_,le_rfl,hw.protocol ?_ (by positivity) he hp⟩
  · rw [pow_succ,mul_assoc]
    exact ha.trans (Nat.mul_le_mul_left _ hu)
  · rw [pow_succ,mul_assoc]
    exact hb.trans (Nat.mul_le_mul_left _ hv)
  exact (Nat.add_le_add_right (rank_pullInputs g
    (fun i : U => l i.val) (fun j : V => e j.val)) 1).trans hr

def charge (r : ℕ) (L : ℝ) :=
  exp (3400017000*Blend.rate (1+log ((r:ℝ)+1)) (1+log (2*L)))

theorem bound (h : Access g q L) (hl : 1 ≤ 2*L) (hr : (commMatrix g).rank ≤ r) :
    detCommComplexity g ≤ height r*(q+1+⌊charge r L⌋₊+1+height r)+3 := by
  obtain ⟨p,k,v,b,hw,hr',he,hb⟩ := Blend.parameters hl r
  have ha : Each g (q+1+b^8500+1) := access_piece h (by linarith) hw ((Nat.add_le_add_right hr 1).trans hr') he
  have hd := Each.cost ha hr (show (bitMatrix g).rank ≤ 2^height r+1 from
    hr.trans ((lt_two_height r).le.trans (by omega)))
  have hp := hw.support.big
  have hj : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hu : b^8500 ≤ ⌊charge r L⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow,charge]
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [hb]
  exact hd.cost_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

end LogRank.Volume
