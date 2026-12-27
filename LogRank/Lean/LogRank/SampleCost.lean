module

public import LogRank.SampleFrequent

/-! Bit costs for a local square at the scale of the rank cap. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Sample

variable {r n N H B : ℕ}

def charge (H : ℕ) := 4096*H^2
def barrier (H : ℕ) := 524288*H^2

theorem small_envelope (hh : 0 < H) : 2*charge H+2 ≤ 2^(16*H) := by
  have hh' : H ≤ 2^H := (Nat.lt_two_pow_self).le
  have hl : 1 ≤ H^2 := pow_pos hh 2
  calc
    _ ≤ 2^14 * H^2 := by unfold charge; omega
    _ ≤ 2^14 * (2^H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh' _)
    _ = 2^(14+H*2) := by rw [← pow_mul,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem degree_envelope (hh : 0 < H) (hr : r+1 ≤ 2^H) (hn : n ≤ r) :
    batchBase r (charge H) n 1 ≤ 2^(45*H) := by
  have hx : 4*(r+1)+1 ≤ 2^(4*H) := by
    calc
      _ ≤ 2^3*2^H := by omega
      _ = 2^(3+H) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : batchPower r (charge H) ≤ 2^(41*H) := by
    unfold batchPower
    refine (Nat.mul_le_mul (Nat.mul_le_mul (small_envelope hh) hr)
        (Nat.pow_le_pow_left hx 6)).trans ?_
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 2*1 ≤ 2^H := (show 2*1 = 2^1 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) hh)
  unfold batchBase
  have hr' := (Nat.le_succ r).trans hr
  have hm : n*(batchPower r (charge H)*(r*(2*1))) ≤ 2^(44*H) := by
    refine (Nat.mul_le_mul (hn.trans hr') (Nat.mul_le_mul hp
      (Nat.mul_le_mul hr' h1))).trans ?_
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.add_le_add_right hm 1).trans
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

theorem degree_cost (hh : 0 < H) (hr : r+1 ≤ 2^H) (hb : B ≤ H)
    (hn : n ≤ r) (hl : r ≤ 32*n) :
    batchBase r (charge H) n 1 ^ (r*B) ≤ (2^charge H)^n := by
  apply le_trans (Nat.pow_le_pow_left (degree_envelope hh hr hn) _)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl hb))
  unfold charge
  rw [show 45*H*(32*n*H) = 1440*H^2*n by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem fee_cost (hh : 0 < H) (hr : r+1 ≤ 2^H) (hN : N ≤ 2^H) (hb : B ≤ H)
    (hn : n ≤ r) (hl : r ≤ 32*n) (hp : 0 < r) :
    2*(N^r*N^r)*fee r n (r*B) ≤ (2^charge H)^n := by
  have hr' := (Nat.le_succ r).trans hr
  have h2 : r*r+1 ≤ 2^(2*H) := by
    rw [two_mul,pow_add]
    have ht := Nat.mul_le_mul hr hr
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at ht
    omega
  have hrH : r ≤ H*r := Nat.le_mul_of_pos_left _ hh
  have h1 : 1 ≤ H*r := Nat.mul_pos hh hp
  unfold fee
  refine (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2)
      (Nat.mul_le_mul (Nat.pow_le_pow_left hN r) (Nat.pow_le_pow_left hN r)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left hr' n) (Nat.mul_le_mul
      (le_refl (2^r)) (Nat.pow_le_pow_left h2 (r*B))))).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_succ',
    ← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hv : H*n ≤ H*r := Nat.mul_le_mul_left H hn
  have hj : 2*H*(r*B) ≤ 2*(H^2*r) := by
    apply le_trans (Nat.mul_le_mul_left (2*H) (Nat.mul_le_mul_left _ hb))
    exact le_of_eq (by ring)
  have hk : H*r ≤ H^2*r :=
    Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hh)
  apply le_trans (b := 7*(H^2*r)) (by omega)
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
  unfold charge
  rw [show 7*(H^2*(32*n)) = 224*H^2*n by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem usable_positions (hr : 64*(B+1) ≤ r) :
    (r+1)/2 + (r*B)/(r/16+1) + r/16 ≤ r ∧
    0 < r/16 ∧ shrink r + r/16 + r/16 ≤ r-r/16 ∧
    r ≤ 32*(r/16) := by
  have hb : (r*B)/(r/16+1) ≤ 16*B := by
    have he : r*B ≤ (16*B)*(r/16+1) :=
      (Nat.mul_le_mul_right B (by omega : r ≤ 16*(r/16+1))).trans_eq (by ring)
    have hm := Nat.div_le_div_right (c := r/16+1) he
    rwa [Nat.mul_div_cancel _ (Nat.succ_pos _)] at hm
  unfold shrink
  omega

end LogRank.Sample
