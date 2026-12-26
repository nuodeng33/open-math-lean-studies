import Mathlib.Tactic.Positivity
import SecondFiniteIdealBatch

namespace MF25.ReflectionSixthPacket.RatJet

/-- Exact radix literal decoder. Each original term uses a 288-bit
monomial key, 32-bit signed numerator code (twice magnitude plus sign), and
16-bit positive denominator. The source generator checks all digit bounds
and verifies the exact roundtrip before emitting each bounded chunk. -/
def decodeRatTerms : ℕ→ℕ→RP
  | 0,_=>[]
  | n+1,z=>
    let k:ℕ:=z%(2^288)
    let v:ℕ:=(z/(2^288))%(2^32)
    let d:ℕ:=(z/(2^320))%(2^16)
    let q:ℚ:=if v%2=0 then ((v/2:ℕ):ℚ) else -((v/2:ℕ):ℚ)
    (k,q/(d:ℚ))::decodeRatTerms n (z/(2^336))

def decodeRatChunks (xs:List (ℕ×ℕ)):RP:=xs.flatMap (fun p=>decodeRatTerms p.1 p.2)

/-- Every explicit small literal retains all three fields of its source. -/
theorem decodeRatTerms_single (k v d:ℕ) (hk:k<2^288) (hv:v<2^32) (hd:d<2^16):
    decodeRatTerms 1 (k+2^288*v+2^320*d)=
      [(k,(if v%2=0 then ((v/2:ℕ):ℚ) else -((v/2:ℕ):ℚ))/(d:ℚ))]:=by
  have h288:0<2^288:=by positivity
  have h32:0<2^32:=by positivity
  have hpow:(2:ℕ)^320=2^288*2^32:=by rw [←pow_add]
  have hsplit:k+2^288*v+2^320*d=k+2^288*(v+2^32*d):=by
    rw [hpow,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hdiv:(k+2^288*(v+2^32*d))/2^288=v+2^32*d:=by
    rw [Nat.add_comm k, Nat.mul_add_div h288, Nat.div_eq_of_lt hk,add_zero]
  have hmod:(k+2^288*(v+2^32*d))%2^288=k:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  have hvmod:(v+2^32*d)%2^32=v:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]
  have hvdiv:(v+2^32*d)/2^32=d:=by
    rw [Nat.add_comm v,Nat.mul_add_div h32,Nat.div_eq_of_lt hv,add_zero]
  have hddiv:(k+2^288*(v+2^32*d))/2^320=d:=by
    rw [hpow,←Nat.div_div_eq_div_mul,hdiv,hvdiv]
  simp only [hsplit,decodeRatTerms,hmod,hdiv,hvmod,hddiv,Nat.mod_eq_of_lt hd]

#print axioms decodeRatTerms_single
end MF25.ReflectionSixthPacket.RatJet
