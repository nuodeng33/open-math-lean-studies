import SixthRatJetSound

namespace MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
variable {A:Type*} [CommRing A] [Algebra ℚ A]
set_option maxHeartbeats 400000

/-- Remove exactly the monomials annihilated by one selected square-zero
variable. The arbitrary position is needed for two distinct directions. -/
def trimRatAt (slot cut:ℕ):RP→RP
  | []=>[]
  | (k,c)::p=>if digit64 k slot≤cut then (k,c)::trimRatAt slot cut p else trimRatAt slot cut p

theorem evalR_trimAt (n slot cut:ℕ) (hs:slot<n) (x:ℕ→A)
    (hz:(x slot)^(cut+1)=0):∀ p,evalR n x (trimRatAt slot cut p)=evalR n x p
  | []=>rfl
  | (k,c)::p=>by
    by_cases h:digit64 k slot≤cut
    · rw [trimRatAt,ite_eq_left h,evalR,evalR_trimAt n slot cut hs x hz p,evalR]
    · rw [trimRatAt,ite_eq_right h,evalR_trimAt n slot cut hs x hz p,evalR]
      rw [evalMKey_zero_high x cut n 0 slot k hs (by omega)
        (by simpa only [Nat.zero_add] using hz),mul_zero,zero_add]

/-- The actual two first-order directions must be truncated separately.
This is not a single total-degree cutoff: the mixed term is retained. -/
def trimBiRat (s t:ℕ) (r:RP):RP:=trimRatAt t 1 (trimRatAt s 1 r)

theorem evalR_trimBi (n s t:ℕ) (hs:s<n) (ht:t<n) (x:ℕ→A)
    (hxs:(x s)^2=0) (hxt:(x t)^2=0) (r:RP):evalR n x (trimBiRat s t r)=evalR n x r:=by
  unfold trimBiRat
  rw [evalR_trimAt n t 1 ht x hxt,evalR_trimAt n s 1 hs x hxs]

/-- Checked sparse product of the genuine two-direction jet; every
external literal is verified by radix arithmetic and both square-zero laws. -/
theorem checked_biJet_mul (n s t:ℕ) (hs:s<n) (ht:t<n) (x:ℕ→A)
    (hxs:(x s)^2=0) (hxt:(x t)^2=0) {d1 d2:ℕ} (hd:d1+d2≤63)
    (p q r:RP) (hp:expsLeR n d1 p=true) (hq:expsLeR n d2 q=true)
    (h:trimBiRat s t (mulRat p q)=r):evalR n x p*evalR n x q=evalR n x r:=by
  rw [←h,evalR_trimBi n s t hs ht x hxs hxt,evalR_mul n x hd p q hp hq]

#print axioms evalR_trimAt
#print axioms evalR_trimBi
#print axioms checked_biJet_mul
end
end MF25.ReflectionSixthPacket.RatJet
