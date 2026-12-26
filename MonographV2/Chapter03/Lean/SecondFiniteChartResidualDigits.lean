import SecondFiniteChartResidual
import Mathlib.Data.List.OfFn

namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 1000000

/-- Executable natural digit of the same actual survivor exponent. This
does not use the non-reducible Finsupp DecidableEq in a kernel certificate. -/
def secondKeyDigit {k:ℕ} (idx:ℕ→Fin k) (j:Fin k):ℕ→ℕ→ℕ→ℕ
  | 0,_,_=>0
  | n+1,i,m=>(if j=idx i then m%64 else 0)+secondKeyDigit idx j n (i+1) (m/64)

theorem secondKeyExponent_apply {k:ℕ} (idx:ℕ→Fin k) (j:Fin k):∀ n i m,
    secondKeyExponent idx n i m j=secondKeyDigit idx j n i m
  | 0,i,m=>rfl
  | n+1,i,m=>by
    rw [secondKeyExponent,add_apply,Finsupp.single_apply,secondKeyExponent_apply idx j n (i+1) (m/64),secondKeyDigit]

def secondKeyDigits {k:ℕ} (idx:ℕ→Fin k) (n i m:ℕ):List ℕ:=
  List.ofFn (fun j=>secondKeyDigit idx j n i m)

theorem secondKeyDigits_eq_iff {k:ℕ} (idx:ℕ→Fin k) (n i m t:ℕ):
    secondKeyDigits idx n i m=secondKeyDigits idx n i t ↔
      secondKeyExponent idx n i m=secondKeyExponent idx n i t:=by
  simp only [secondKeyDigits,List.ofFn_inj,←secondKeyExponent_apply]
  constructor
  · intro h;ext j;exact congrFun h j
  · intro h;rw [h]

def secondResidualCoeffDigits {k:ℕ} (idx:ℕ→Fin k) (n t:ℕ):RP→ℚ
  | []=>0
  | (m,c)::p=>(if secondKeyDigits idx n 0 t=secondKeyDigits idx n 0 m then c else 0)+secondResidualCoeffDigits idx n t p

theorem secondResidualCoeffDigits_eq {k:ℕ} (idx:ℕ→Fin k) (n t:ℕ):∀ p:RP,
    secondResidualCoeffDigits idx n t p=secondResidualCoeff idx n (secondKeyExponent idx n 0 t) p
  | []=>rfl
  | (m,c)::p=>by simp only [secondResidualCoeffDigits,secondResidualCoeff,secondResidualCoeffDigits_eq idx n t p,secondKeyDigits_eq_iff]

theorem secondResidual_rank_excluded_digits {k l:ℕ} (a:Fin l→E) (z:Fin k→E)
    (ha:AlgebraicIndependent ℚ a) (hrec:∀ j,a j∈IntermediateField.adjoin ℚ (Set.range z))
    (hsize:k≤l) (S:Finset ℕ) (idx:ℕ→Fin k) (x:ℕ→E) (hxy:∀ j∈S,(z∘idx) j=x j)
    (n:ℕ) (p:RP) (hs:secondRowSupport S n p=true) (hzero:evalR n x p=0)
    (t:ℕ) (hnz:secondResidualCoeffDigits idx n t p≠0):False:=by
  rw [secondResidualCoeffDigits_eq] at hnz
  exact secondResidual_rank_excluded a z ha hrec hsize S idx x hxy n p hs hzero _ hnz

#print axioms secondKeyDigits_eq_iff
#print axioms secondResidualCoeffDigits_eq
#print axioms secondResidual_rank_excluded_digits
end
end MultiplicationBudget.BReflection.QuarterRank
