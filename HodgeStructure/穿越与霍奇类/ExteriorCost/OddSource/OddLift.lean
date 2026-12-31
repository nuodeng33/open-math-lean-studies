import OddResidue

namespace OddSource

variable {S : Set ℤ} {u c l b a q : ℤ}

theorem liftShort (hb : b ∈ S) (hp : 1 < b) (hs : ∀ t ∈ S, 1 ≤ t ∧ t ≤ b)
    (hu : Word S u l c) (hd : b ∣ 1-u) :
    ∃ k w, Word S 1 k w ∧ k ≤ 2*l ∧ w ≤ b*k := by
  obtain ⟨j,hj⟩ := hd
  have hbnd := wordBound hu hs
  have hx : b*|j| ≤ 1+b*l := by
    have h := abs_sub 1 u
    rw [hj, abs_mul, abs_of_nonneg (show 0 ≤ b by omega), abs_one] at h
    exact h.trans (by omega)
  have hy : |j| ≤ l := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ |j|-l-1 by omega) (show 0 ≤ b by omega)]
  have htot := Word.join hu (Word.term hb j)
  rw [show u+b*j=1 by omega] at htot
  exact ⟨_,_,htot,by omega,(wordBound htot hs).2.2⟩

theorem primitiveIff : Primitive S ↔ ∃ k w, Word S 1 k w := by
  constructor
  · intro hs
    obtain ⟨b,hb,hnd⟩ := hs 2 (by decide)
    have hp : 0 < |b| := by
      rw [abs_pos]
      intro h
      exact hnd (by rw [h]; exact Int.dvd_zero _)
    obtain ⟨u,l,c,hu,⟨j,hj⟩,_⟩ := shortResidue hs hp
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h] at hj
      have hr := Word.join hu (Word.term hb j)
      rw [show u+b*j=1 by omega] at hr
      exact ⟨_,_,hr⟩
    · rw [abs_of_nonpos h, neg_mul, ← mul_neg] at hj
      have hr := Word.join hu (Word.term hb (-j))
      rw [show u+b*(-j)=1 by omega] at hr
      exact ⟨_,_,hr⟩
  · rintro ⟨_,_,h⟩
    exact necessary h

def Strict (S : Set ℤ) (q : ℤ) : Prop := Covers S (2*q-2) (4*q^2-2*q-2)

theorem strictSmall (hq : 6 ≤ q) (hb : b ≤ 2*q+2) (hs : ∀ t ∈ S, 1 ≤ t ∧ t ≤ b)
    (hu : Word S 1 l c) (hl : l ≤ 2*q-3) : Strict S q := by
  have hr := wordBound hu hs
  refine ⟨_,_,hu,by omega,?_⟩
  have hc := mul_le_mul_of_nonneg_right hb hr.1
  have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*q+2 by omega)
  nlinarith [hr.2.2]

theorem strictNonCoprime (hq : 6 ≤ q) (hbound : b ≤ 2*q+2) (hb : b ∈ S)
    (hs : ∀ t ∈ S, 1 ≤ t ∧ t ≤ b) (hp : Primitive S)
    (ha : a ∈ S) (hlt : a < b) (hg : (a.gcd b : ℤ) ≠ 1) : Strict S q := by
  have ha1 := (hs a ha).1
  have hnd : ¬ b ∣ a := fun h => (Int.le_of_dvd (by omega) h).not_gt hlt
  obtain ⟨hpos,hsmall⟩ := smallDivisor (by omega) hnd
  obtain ⟨_,_,_,hu,hd,hlen⟩ := correctResidue ha (by omega) hsmall (shortResidue hp hpos)
  obtain ⟨_,_,h,hk,_⟩ := liftShort hb (by omega) hs hu hd
  exact strictSmall hq hbound hs h (by omega)

end OddSource
