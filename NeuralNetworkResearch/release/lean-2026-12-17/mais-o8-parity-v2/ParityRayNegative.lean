import ParityRayRational

/-! Remaining off-centre negative-price family: 20 intervals with
consecutive integer endpoints. Only these 40 short sums are evaluated. -/
namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def excludes (v b m z : ℤ) : Prop :=
  fast false v.toNat b.toNat z.toNat < 2*762055129*m ∧
  2*762055129*m < fast false v.toNat b.toNat (z+1).toNat

theorem excludes_ok {v b m z a : ℤ} (hv : 0 ≤ v) (hb : 0 < b)
    (hz : b ≤ z) (ha : b ≤ a) (hx : excludes v b m z)
    (he : deficit v (-b) a = 762055129*m) : False := by
  obtain ⟨hl,hu⟩ := hx
  have hb' : 0 < b.toNat := by omega
  rw [←fast_ok _ _ _ _ hb'] at hl hu
  simp only [Bool.false_eq_true,if_false,Int.toNat_of_nonneg hv, Int.toNat_of_nonneg hb.le,
    Int.toNat_of_nonneg (show 0 ≤ z by omega), Int.toNat_of_nonneg (show 0 ≤ z+1 by omega)] at hl hu
  have hl' : z < a := compare (by unfold cone;omega)
    (show deficit v (-b) z < deficit v (-b) a by linarith only [hl,he])
  have hu' : a < z+1 := compare (by unfold cone;omega)
    (show deficit v (-b) a < deficit v (-b) (z+1) by linarith only [hu,he])
  omega

private theorem offneg {m : ℤ} (hl : 17 ≤ m) (hu : m ≤ 29) :
    excludes (2717*m-113) (12*m-1) m (if m < 20 then 21*m-3 else 21*m-4) := by
  unfold excludes
  interval_cases m <;> decide +kernel

private theorem offpos {m : ℤ} (hl : 23 ≤ m) (hu : m ≤ 29) :
    excludes (2717*m+113) (12*m+1) m (21*m-2) := by
  unfold excludes
  interval_cases m <;> decide +kernel

theorem neg227 {a b μ m : ℤ} (hm : 0 < m) (hm' : m ≤ 29)
    (hμ : 0 < μ) (hμb : μ ≤ b) (hμm : μ = 1361*m-113*b)
    (hd : -1 ≤ b-12*m) (hd' : b-12*m ≤ 1) (ha : b ≤ a)
    (he : deficit (226*b+μ) (-b) a = 762055129*m) : False := by
  rcases lt_trichotomy b (12*m) with h|h|h
  · rw [show 226*b+μ = 2717*m-113 by omega,show b=12*m-1 by omega] at he
    exact excludes_ok (by omega) (by omega) (by split <;> omega) (by omega)
      (offneg (by omega) hm') he
  · rw [show 226*b+μ=m*2717 by omega,show -b=m*(-12) by omega] at he
    exact elimB227 hm hm' (by omega) (by omega) he
  · rw [show 226*b+μ = 2717*m+113 by omega,show b=12*m+1 by omega] at he
    exact excludes_ok (by omega) (by omega) (by omega) (by omega)
      (offpos (by omega) hm') he

#print axioms neg227
end MAIS.CoinLine.ParityIsolation.Select
