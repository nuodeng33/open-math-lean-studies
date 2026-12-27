import SecondFiniteBiJetCoeff
import SixthRatJetSound

namespace MultiplicationBudget.BReflection.Semilinear
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
variable {E:Type} [CommRing E]

/-- Evaluating a key uses exactly its indicated low radix digits. -/
theorem finiteBi_evalMKey_mod (x:ℕ→E):∀ n i k,
    evalMKey x n i (k%64^n)=evalMKey x n i k
  | 0,i,k=>rfl
  | n+1,i,k=>by
    rw [evalMKey,evalMKey,pow_succ',Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,
      finiteBi_evalMKey_mod x n (i+1) (k/64)]

/-- The two marker slots have scalar value one following extraction;
removing both leaves exactly the original low 43 coordinates. -/
theorem finiteBi_evalMKey_plain (x:ℕ→E):∀ n i k,i+n=43→
    evalMKey (finiteBiPlain x) (n+2) i k=evalMKey x n i k
  | 0,i,k,hi=>by
    have he:i=43:=by omega
    subst i
    simp [evalMKey,finiteBiPlain]
  | n+1,i,k,hi=>by
    have h43:i≠43:=by omega
    have h44:i≠44:=by omega
    change finiteBiPlain x i^(k%64)*evalMKey (finiteBiPlain x) (n+2) (i+1) (k/64)=x i^(k%64)*evalMKey x n (i+1) (k/64)
    rw [finiteBi_evalMKey_plain x n (i+1) (k/64) (by omega)]
    simp [finiteBiPlain,h43,h44]

variable [Algebra ℚ E]

def finiteBiErase (p:RP):RP:=p.map fun a=>(a.1%64^43,a.2)

theorem finiteBi_evalR_erase (x:ℕ→E):∀ p:RP,
    evalR 45 (finiteBiPlain x) p=evalR 43 x (finiteBiErase p)
  | []=>rfl
  | (m,q)::p=>by
    simp only [finiteBiErase,List.map_cons,evalR]
    rw [show evalMKey (finiteBiPlain x) 45 0 m=evalMKey x 43 0 m from
      finiteBi_evalMKey_plain x 43 0 m (by decide),finiteBi_evalMKey_mod x 43 0 m]
    exact congrArg (fun a=>algebraMap ℚ E q*evalMKey x 43 0 m+a) (finiteBi_evalR_erase x p)

#print axioms finiteBi_evalMKey_mod
#print axioms finiteBi_evalMKey_plain
#print axioms finiteBi_evalR_erase
end
end MultiplicationBudget.BReflection.Semilinear
