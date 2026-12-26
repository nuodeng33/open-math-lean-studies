import SixthRatJetSound

namespace MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.TransferBase64

theorem evalMKey_single {A : Type*} [CommRing A] (x : ℕ → A)
    (k : ℕ) (hk : k < 64) : ∀ (n i j : ℕ), j < n →
      evalMKey x n i (k * 64^j) = x (i+j)^k
  | 0, _, _, h => by omega
  | n+1, i, 0, _ => by
    rw [pow_zero,mul_one,evalMKey,Nat.mod_eq_of_lt hk,Nat.div_eq_of_lt hk,
      evalMKey_zero,mul_one,Nat.add_zero]
  | n+1, i, j+1, hj => by
    rw [pow_succ,← mul_assoc,evalMKey,Nat.mul_mod_left,Nat.mul_div_cancel _
      (by decide : 0 < 64),pow_zero,one_mul,evalMKey_single x k hk n (i+1) j (by omega)]
    rw [show i+1+j=i+(j+1) by omega]

theorem evalR_literal {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : ℕ → A) (n k : ℕ) (c : ℚ) (a : A) (h : evalMKey x n 0 k = a) :
    evalR n x [(k,c)] = algebraMap ℚ A c * a := by
  rw [evalR,evalR,h,add_zero]

#print axioms evalMKey_single
#print axioms evalR_literal
end MF25.ReflectionSixthPacket.RatJet
