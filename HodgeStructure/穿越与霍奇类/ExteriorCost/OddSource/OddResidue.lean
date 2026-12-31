import OddCentered

namespace OddSource

variable {S : Set ℤ} {m a : ℤ}

def Short (S : Set ℤ) (m : ℤ) : Prop :=
  ∃ z l c, Word S z l c ∧ m ∣ 1-z ∧ 2*l ≤ m

theorem correctResidue (ha : a ∈ S)
    (hg : 1 < (a.gcd m : ℤ)) (hsmall : (a.gcd m : ℤ) < m)
    (hs : Short S (a.gcd m)) :
    ∃ z l c, Word S z l c ∧ m ∣ 1-z ∧ 4*l ≤ m+4 := by
  obtain ⟨z,l,c,hw,hd,hcost⟩ := hs
  obtain ⟨t,ht⟩ := Int.gcd_dvd_right a m
  have ht2 : 2 ≤ t := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr (show t ≤ 1 by omega))
      (show 0 ≤ (a.gcd m : ℤ) by omega)]
  obtain ⟨k,hk,hlen⟩ := offset rfl hd ht.symm (show 0 < t by omega)
  refine ⟨_,_,_,Word.join hw (Word.term ha k), ?_, ?_⟩
  · rw [← sub_sub]
    exact hk
  · nlinarith [mul_nonneg (show 0 ≤ (a.gcd m : ℤ)-2 by omega)
        (show 0 ≤ t-2 by omega)]

theorem shortResidue {m : ℤ} (hs : Primitive S) (hm : 0 < m) : Short S m := by
  by_cases h : m = 1
  · subst m
    exact ⟨_,_,_,Word.empty, by simp, by decide⟩
  obtain ⟨a,ha,hnd⟩ := hs m (by omega)
  obtain ⟨hg,hsmall⟩ := smallDivisor hm hnd
  by_cases h1 : (a.gcd m : ℤ) = 1
  · obtain ⟨x,y,he,hcost⟩ := centerPair h1 hm
    exact ⟨_,_,_,Word.term ha x, ⟨y,by omega⟩, hcost⟩
  have ih := shortResidue hs hg
  obtain ⟨z,l,c,hw,hd,hcost⟩ := correctResidue ha (by omega) hsmall ih
  have hm4 : 4 ≤ m := by
    obtain ⟨t,ht⟩ := Int.gcd_dvd_right a m
    have ht2 : 2 ≤ t := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr (show t ≤ 1 by omega))
        (show 0 ≤ (a.gcd m : ℤ) by omega)]
    have h2 : 2 ≤ (a.gcd m : ℤ) := by omega
    nlinarith [mul_nonneg (show 0 ≤ (a.gcd m : ℤ)-2 by omega)
      (show 0 ≤ t-2 by omega)]
  exact ⟨z,l,c,hw,hd,by omega⟩
termination_by m.toNat
decreasing_by omega

end OddSource
