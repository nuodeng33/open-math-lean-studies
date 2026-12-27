module

public import LogRank.SupportedPower

/-!
Separate the ingredients actually used in the growth obstructions.
Only rank retention and a lower support bound are needed here.
The full feature-stability objective is not assumed to tensorize.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open Dilute Exceptional Sparse ProductGrowth Finset
variable {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {n k H b : ℕ}

def price (H : ℕ) := 2^26*H^6

def Retains (f : X → Y → Bool) (H : ℕ) : Prop :=
  Keeps f (4*budget H) 1 (price H)

structure Guard (f : X → Y → Bool) (H : ℕ) : Prop where
  rank : budget H ≤ (bitMatrix f).rank
  height : LogRank.height (bitMatrix f).rank ≤ H
  keep : Retains f H
  spread : Spread f H (H^2)

omit [Fintype Y] in
theorem retains_of_copies (hk : Keeps f (8*budget H*n) (2*n) (price H))
    (hn : 0 < n) : Retains f H := by
  intro U hu
  have ht := hk U hu
  rw [show 8*budget H*n = 2*n*(4*budget H) by ring,
    Nat.mul_assoc (2*n),Nat.mul_assoc (2*n),← Nat.mul_add] at ht
  rw [Nat.one_mul]
  exact Nat.le_of_mul_le_mul_left ht (by positivity)

theorem Retains.lock (hl : Retains f H) (hr : 0 < (bitMatrix f).rank)
    (hk : 0 < k) (he : k ≤ budget H) (hb : b ≤ price H) : Locked f k b := by
  intro U hu ht
  have hh : Keeps f (4*budget H) 1 (price H) := hl
  have hx := hh.weaken hb U (by rwa [Nat.mul_comm])
  have hy := (le_retain (Nat.mul_pos (by decide : 0 < 2) hk)).mp ht
  have hz := rank_pullInputs f (Subtype.val : ↥U → X) id
  change (bitMatrix (strip f U)).rank ≤ (bitMatrix f).rank at hz
  have hd := Nat.mul_le_mul_left (budget H-k) hz
  rw [Nat.sub_mul,Nat.sub_mul] at hd
  have ht₁ := Nat.mul_le_mul_right (bitMatrix f).rank he
  have ht₂ := Nat.mul_le_mul_right (bitMatrix (strip f U)).rank he
  rw [Nat.mul_assoc 4,Nat.mul_assoc 4,one_mul] at hx
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2] at hy
  omega

omit [Fintype Y] in
theorem Guard.pos (h : Guard f H) : 0 < H := (height_pos _).trans_le h.height

omit [Fintype Y] in
theorem Guard.large (h : Guard f H) : 64 ≤ (bitMatrix f).rank := by
  apply le_trans _ h.rank
  exact Nat.le_mul_of_pos_right _ (pow_pos h.pos _)

theorem Guard.big (h : Guard f H) (U : Finset X)
    (hd : Fintype.card X ≤ U.card * 2^b)
    (hk : 0 < k) (he : k ≤ budget H) (hb : b ≤ price H) :
    ¬ Thin f (retain (2*k) (bitMatrix f).rank) U :=
  h.keep.lock ((by decide : 0 < 64).trans_le h.large) hk he hb U hd

omit [Fintype Y] in
theorem Guard.limit (h : Guard f H) : H ≤ budget H := by
  have hh := Nat.pow_le_pow_right h.pos (by decide : 1 ≤ 2)
  rw [pow_one] at hh
  unfold budget
  omega

theorem Guard.no_witness (h : Guard f H) : ¬ Exceptional.Witness f H := by
  rintro ⟨F,hF,hb,he,P,hp,h₁,hn⟩
  have hz := h.pos
  have hk : 0 < budget H := hz.trans_le h.limit
  have hc : H+Exceptional.cost H ≤ price H := by
    have h₁' := Nat.pow_le_pow_right hz (by decide : 1 ≤ 6)
    rw [pow_one] at h₁'
    have h₂' := Nat.pow_le_pow_right hz (by decide : 2 ≤ 6)
    unfold Exceptional.cost price budget
    rw [show 64*(64*H^2)^3 = 2^24*H^6 by ring]
    omega
  have ht := (h.keep.lock ((by decide : 0 < 64).trans_le h.large) hk le_rfl hc).transfer hb he
  let _ := hF.to_subtype
  exact hn (ht.outside (by rw [he]; exact h.height) (by rw [he]; exact h.rank) hp h₁)

end LogRank.Unified
