import OddPairs

namespace OddSource

variable {S : Set ℤ} {a b q : ℤ}

theorem strictPair (hq : 6 ≤ q) (hbound : b ≤ 2*q+2) (hb : b ∈ S)
    (hs : ∀ t ∈ S, 1 ≤ t ∧ t ≤ b) (hp : Primitive S)
    (ha : a ∈ S) (hlt : a < b) (ha2 : 2 ≤ a)
    (hneq : ¬(a = 2*q-1 ∧ b = 2*q+1)) : Strict S q := by
  by_cases hg : (a.gcd b : ℤ) = 1
  swap
  · exact strictNonCoprime hq hbound hb hs hp ha hlt hg
  by_cases hc : a = b-1
  · have hu := Word.join (Word.term ha (-1)) (Word.term hb 1)
    rw [show a*(-1)+b*1=1 by omega] at hu
    exact strictSmall hq hbound hs hu (by norm_num; omega)
  by_cases hf : a = b-3
  · obtain ⟨x,y,he,hk⟩ := thirdStep (by omega) hf hg
    have hu := Word.join (Word.term ha x) (Word.term hb y)
    rw [he] at hu
    exact strictSmall hq hbound hs hu (by omega)
  obtain ⟨x,y,he,hx,hy,hy'⟩ := pickPair ha2 (by omega) hg
  have htot := Word.join (Word.term ha x) (Word.term hb y)
  rw [he] at htot
  have hcst := (wordBound htot hs).2.2
  by_cases hodd : b ≤ 2*q+1
  · have hl : |x| + |y| ≤ 2*q-2 := by omega
    refine coverPair ha hb he hl ?_
    have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ b by omega)
    have h2 := mul_le_mul_of_nonneg_right hodd (show 0 ≤ 2*q-2 by omega)
    nlinarith
  have htop : b = 2*q+2 := by omega
  have haodd : ¬ 2 ∣ a := by
    intro hd
    have hh : 2 ∣ b := by omega
    have ht : (2 : ℕ) ∣ a.gcd b := Int.dvd_gcd hd hh
    omega
  have hsmall : a ≤ 2*q-3 := by omega
  have hxu : |x| ≤ q := by omega
  have hyu : |y| ≤ q-2 := by omega
  refine coverPair ha hb he (by omega) ?_
  have h1 := mul_le_mul_of_nonneg_left hxu (show 0 ≤ a by omega)
  have h2 := mul_le_mul_of_nonneg_left hyu (show 0 ≤ b by omega)
  have h3 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ q by omega)
  rw [htop] at h2 ⊢
  nlinarith

end OddSource
