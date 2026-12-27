import SecondFiniteBiJetExtract
import SecondActualDualRows
import SecondFiniteScaleJetSound

namespace MultiplicationBudget.BReflection.Semilinear
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 900000
variable {E:Type} [CommRing E]

private theorem finiteBiPick_add (j:ℕ) (a b:DualNumber (DualNumber E)):
    finiteScalePick j (a+b)=finiteScalePick j a+finiteScalePick j b:=by
  have hc:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases hc with h|h|h|h <;> simp [finiteScalePick,h]
private theorem finiteBiPick_zero (j:ℕ):finiteScalePick j (0:DualNumber (DualNumber E))=0:=by
  have hc:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases hc with h|h|h|h <;> simp [finiteScalePick,h]

/-- Exactly the first/second selected component of a literal marker monomial.
Terms with either exponent above one vanish; the mixed (1,1) term survives. -/
theorem finiteBiPick_monomial (c i k:ℕ) (r:E):
    finiteScalePick c (finiteBiScalar r*(finiteBiFirst (E:=E))^i*(finiteBiSecond (E:=E))^k)=
      if i=c%2 ∧ k=c/2%2 then r else 0:=by
  by_cases hi:2 ≤ i
  · have hpow:(finiteBiFirst (E:=E))^i=0:=by
      rw [show i=2+(i-2) by omega,pow_add,finiteBiFirst_sq,zero_mul]
    have hn:¬(i=c%2 ∧ k=c/2%2):=by omega
    rw [hpow,mul_zero,zero_mul,finiteBiPick_zero,ite_eq_right hn]
  by_cases hk:2 ≤ k
  · have hpow:(finiteBiSecond (E:=E))^k=0:=by
      rw [show k=2+(k-2) by omega,pow_add,finiteBiSecond_sq,zero_mul]
    have hn:¬(i=c%2 ∧ k=c/2%2):=by omega
    rw [hpow,mul_zero,finiteBiPick_zero,ite_eq_right hn]
  have hI:i=0∨i=1:=by omega
  have hK:k=0∨k=1:=by omega
  have hm:finiteBiScalar r*(finiteBiFirst (E:=E))^i*(finiteBiSecond (E:=E))^k=finiteJetMonomial (i+2*k) r:=by
    rw [finiteJetMonomial_bi,show (i+2*k)%2=i by omega,show (i+2*k)/2%2=k by omega]
  rw [hm]
  have hC:c%4=0∨c%4=1∨c%4=2∨c%4=3:=by omega
  rcases hC with h|h|h|h
  all_goals
    have h0:c%2=c%4%2:=by omega
    have h1:c/2%2=c%4/2:=by omega
    rw [h0,h1,h]
    rcases hI with hI|hI <;> rcases hK with hK|hK <;>
      subst i <;> subst k <;>
      norm_num [finiteScalePick,finiteJetMonomial,h] <;> rfl

/-- Retain exactly the required bidegree from the original sparse list. -/
def finiteBiRetain (n c:ℕ) (p:RP):RP:=
  p.filter (fun a=>finiteBiDegree 43 n 0 a.1 == c%2 && finiteBiDegree 44 n 0 a.1 == c/2%2)

variable [Algebra ℚ E]
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T

theorem finiteBi_evalR_selected (x:ℕ→E) (n c:ℕ):∀ p:RP,
    finiteScalePick c (evalR n (finiteBiLabels x) p)=evalR n (finiteBiPlain x) (finiteBiRetain n c p)
  | []=>by exact finiteBiPick_zero c
  | (m,q)::p=>by
    rw [evalR,finiteBiPick_add,finiteBi_evalR_selected x n c p,finiteBi_evalMKey_split x n 0 m]
    have hq:finiteBiScalar (algebraMap ℚ E q)=algebraMap ℚ (DualNumber (DualNumber E)) q:=
      congrArg (fun g:ℚ→+*DualNumber (DualNumber E)=>g q)
        (RingHom.ext_rat ((finiteBiScalar (E:=E)).comp (algebraMap ℚ E)) (algebraMap ℚ (DualNumber (DualNumber E))))
    have hprod:algebraMap ℚ (DualNumber (DualNumber E)) q *
        (finiteBiScalar (evalMKey (finiteBiPlain x) n 0 m)*
          (finiteBiFirst (E:=E))^(finiteBiDegree 43 n 0 m)*(finiteBiSecond (E:=E))^(finiteBiDegree 44 n 0 m))=
        finiteBiScalar (algebraMap ℚ E q*evalMKey (finiteBiPlain x) n 0 m)*
          (finiteBiFirst (E:=E))^(finiteBiDegree 43 n 0 m)*(finiteBiSecond (E:=E))^(finiteBiDegree 44 n 0 m):=by
      rw [←hq,map_mul];ring
    rw [hprod,finiteBiPick_monomial]
    by_cases h:finiteBiDegree 43 n 0 m=c%2 ∧ finiteBiDegree 44 n 0 m=c/2%2
    · have hh:finiteBiRetain n c ((m,q)::p)=(m,q)::finiteBiRetain n c p:=by simp [finiteBiRetain,h.1,h.2]
      rw [hh,evalR,ite_eq_left h]
    · have hh:finiteBiRetain n c ((m,q)::p)=finiteBiRetain n c p:=by simp [finiteBiRetain,h]
      rw [hh,ite_eq_right h,zero_add]

#print axioms finiteBiPick_monomial
#print axioms finiteBi_evalR_selected
end
end MultiplicationBudget.BReflection.Semilinear
