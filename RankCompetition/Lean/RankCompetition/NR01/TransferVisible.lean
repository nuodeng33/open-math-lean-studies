module

public import RankCompetition.NR01.TransferSigns
public import RankCompetition.NR01.TransferTriangleEven

/-! The visible-mask test uses the original factorization. It does not
require a simple lift, a generically perturbed lift, or control of the
vertices over the interior of the polygon. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ}

lemma prediction_of_capacity (hn : 3 ≤ n)
    (h : 8 * n^2 ≤ (8+r%2)*2^r) : prediction n ≤ r := by
  let k := Nat.clog 2 n
  have hk : 2 ≤ k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
  have hl : 2^(k-1) < n :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by change k-1 < k; omega)
  have hl' := Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)
  have h₁ : 2*k-1 ≤ r := by
    by_contra! hr
    by_cases he : r = (k-1)*2
    · have hm : r%2 = 0 := by omega
      rw [hm,he,pow_mul] at h
      omega
    have hpow := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (show r+1 ≤ (k-1)*2 by omega)
    rw [pow_succ,pow_mul] at hpow
    have hi := Nat.mul_le_mul_right (2^r) (show 8+r%2 ≤ 9 by omega)
    omega
  change (if n ≤ 2^(k-1)+2^(k-2) then 2*k-1 else 2*k) ≤ r
  split
  · exact h₁
  next h₂ =>
    by_contra! hr
    have hm : r%2 = 1 := by omega
    have he : r = (k-2)*2+3 := by omega
    have hp : 2^(k-1) = 2^(k-2)*2 := by
      rw [← pow_succ,show k-2+1 = k-1 by omega]
    have ht := Nat.pow_lt_pow_left (show 3 * 2^(k-2) < n by omega) (by decide : 2 ≠ 0)
    rw [mul_pow] at ht
    rw [hm,he,pow_add,pow_mul] at h
    omega

variable {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {A : Fin n → Finset (Fin r)} {S : Finset (Finset (Fin r))}

theorem Masks.lower_rainbow (hm : Masks u v A) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hs : Partition S)
    (hc : ∀ B ∈ S, ∀ i, (A i ∩ B).card = 1) :
    prediction n ≤ r := by
  have h := (hm.reversible hn hv he).rainbow hs hc
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact prediction_of_capacity hn (Nat.mul_le_mul (by omega) h)

theorem Masks.lower_triangle (hm : Masks u v A) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hs : Partition S)
    {D : Finset (Fin r)} (hd : D ∈ S) (h₃ : D.card = 3)
    (hc : ∀ i, (A i ∩ D).card = 2)
    (hd' : ∀ B ∈ S, B ≠ D → ∀ i, (A i ∩ B).card = 1) :
    prediction n ≤ r := by
  have hv' := hm.reversible hn hv he
  apply prediction_of_capacity hn
  by_cases hr : r%2 = 1
  · have h := hv'.triangular hs hd h₃ hc hd'
    rw [Fintype.card_fin,Fintype.card_fin] at h
    rw [hr]
    exact h
  have h := hv'.triangular_even hs hd h₃ hc hd' (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact Nat.mul_le_mul (by omega) h

/-- A necessary test for every original-model factorization, using
every selected subset of the labels, in either orientation. -/
theorem Masks.capacity_test (hm : Masks u v A) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (T : Finset (Fin r)) :
    ∑ i, √((2:ℝ)^(A i ∩ T).card) ≤ (codes A T).card :=
  (hm.reversible hn hv he).weighted T

end RankCompetition.NR01.Transfer
