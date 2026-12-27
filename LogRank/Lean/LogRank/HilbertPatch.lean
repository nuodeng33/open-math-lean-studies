module

public import LogRank.HilbertSparse

/-! Combining the power criterion with the sparse terminal phase
retains the smaller cost when the power parameter is close to the
square root of the rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {l B j t R a c : ℕ} {S : Finset X} {T : Finset Y}

def price (j t : ℕ) := 4096*(t+1)*2^j+SparsePhase.areaCost (j+1)

theorem initial [Nonempty X] [Nonempty Y] (hb : 0 < B) (hl : 0 < l)
    (hf : hilbert f l ≤ B^(l*2)) (hu : B*l ≤ 2^j) (hr : (bitMatrix f).rank ≤ R)
    (hc : R ≤ 4^(j+t)+1) : SignTest.Patch f R (price j t) := by
  obtain ⟨b,hm⟩ := SparsePhase.minority f
  obtain ⟨U,V,ha,hg⟩ := start hb hl hf (show 0 < 4^t by positivity) hm
  have hp := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le ha)
  let _ := (card_pos.mp (Nat.pos_of_mul_pos_right hp)).to_subtype
  let _ := (card_pos.mp (Nat.pos_of_mul_pos_left hp)).to_subtype
  have hk : (bitMatrix (block f U V)).rank ≤ R :=
    (rank_pullInputs f (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).trans hr
  have hj : R+1 ≤ 4^t*4^(j+1) := by
    rw [← pow_add,← add_assoc,Nat.add_comm t j,pow_succ]
    have : 0 < 4^(j+t) := by positivity
    omega
  obtain ⟨A,D,hs,he⟩ := SparsePhase.finish hg hk (by positivity) hj
  rw [Fintype.card_coe,Fintype.card_coe] at hs
  refine ⟨ambient A,ambient D,b,?_,?_⟩
  · rw [stable_ambient_card,stable_ambient_card,price,pow_add]
    apply (ha.trans (Nat.mul_le_mul_left _ hs)).trans
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    rw [← pow_succ',show (4:ℕ)=2^2 from rfl,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.mul_le_mul_left (t+1) hu])
  rw [SignTest.miss_ambient,stable_ambient_card,stable_ambient_card]
  exact he

theorem swapped (h : SignTest.Patch (Function.swap f) R a) : SignTest.Patch f R a := by
  obtain ⟨A,D,b,ha,he⟩ := h
  refine ⟨D,A,b,by rwa [Nat.mul_comm (Fintype.card X),Nat.mul_comm D.card],?_⟩
  have hh : misses f D A b = misses (Function.swap f) A D b := by
    apply Nat.cast_injective (R := ℝ)
    rw [miss_total,miss_total,sum_comm]
  rwa [hh,Nat.mul_comm D.card]

theorem lift (h : SignTest.Patch (block f S T) R c)
    (hs : Fintype.card X*Fintype.card Y ≤ 2^a*(S.card*T.card)) :
    SignTest.Patch f R (a+c) := by
  obtain ⟨A,_,D,_,b,ha,he⟩ := SignTest.inside h
  refine ⟨A,D,b,?_,he⟩
  rw [pow_add,Nat.mul_assoc]
  exact hs.trans (Nat.mul_le_mul_left _ ha)

end LogRank.Correlation
