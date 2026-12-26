import SecondFiniteChartSupport
import SixthRatJetNaturality

namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

/-- Exact radix exponent after reindexing the surviving variables. -/
def secondKeyExponent {k:ℕ} (idx:ℕ→Fin k):ℕ→ℕ→ℕ→(Fin k→₀ℕ)
  | 0,_,_=>0
  | n+1,i,m=>Finsupp.single (idx i) (m%64)+secondKeyExponent idx n (i+1) (m/64)

/-- Literal original sparse rational row, interpreted as a genuine
multivariate polynomial in the survivor coordinates. -/
def secondResidualPoly {k:ℕ} (idx:ℕ→Fin k) (n:ℕ):RP→MvPolynomial (Fin k) ℚ
  | []=>0
  | (m,c)::p=>MvPolynomial.monomial (secondKeyExponent idx n 0 m) c+secondResidualPoly idx n p

def secondResidualCoeff {k:ℕ} (idx:ℕ→Fin k) (n:ℕ) (d:Fin k→₀ℕ):RP→ℚ
  | []=>0
  | (m,c)::p=>(if d=secondKeyExponent idx n 0 m then c else 0)+secondResidualCoeff idx n d p

/-- The reindexed polynomial coefficient equals this exact finite rational
calculation, including possible collisions. The nonzero certificate is a
coefficient, not merely a syntactic nonempty list. -/
theorem secondResidual_coeff {k:ℕ} (idx:ℕ→Fin k) (n:ℕ) (d:Fin k→₀ℕ):∀ p:RP,
    (secondResidualPoly idx n p).coeff d=secondResidualCoeff idx n d p
  | []=>by simp [secondResidualPoly,secondResidualCoeff]
  | (m,c)::p=>by simp only [secondResidualPoly,AddMonoidAlgebra.coeff_add,add_apply,MvPolynomial.coeff_monomial,secondResidual_coeff idx n d p,secondResidualCoeff]

theorem secondResidual_monomial_eval {k:ℕ} (idx:ℕ→Fin k) (z:Fin k→E):∀ n i m c,
    MvPolynomial.aeval z (MvPolynomial.monomial (secondKeyExponent idx n i m) c)=
      algebraMap ℚ E c*evalMKey (z∘idx) n i m
  | 0,i,m,c=>by simp [secondKeyExponent,evalMKey,MvPolynomial.monomial_zero']
  | n+1,i,m,c=>by
    rw [secondKeyExponent,MvPolynomial.monomial_single_add,map_mul,map_pow,MvPolynomial.aeval_X,
      secondResidual_monomial_eval idx z n (i+1) (m/64),evalMKey]
    simp only [Function.comp_apply]
    ring

theorem secondResidual_eval {k:ℕ} (idx:ℕ→Fin k) (z:Fin k→E) (n:ℕ):∀ p:RP,
    MvPolynomial.aeval z (secondResidualPoly idx n p)=evalR n (z∘idx) p
  | []=>by simp [secondResidualPoly,evalR]
  | (m,c)::p=>by rw [secondResidualPoly,map_add,secondResidual_monomial_eval idx z n 0 m c,secondResidual_eval idx z n p,evalR]

omit [Algebra ℚ E] in theorem secondKey_support_eval_agree (S:Finset ℕ) (x y:ℕ→E) (hxy:∀ j∈S,x j=y j):∀ n i m,
    secondKeySupport S n i m=true→evalMKey x n i m=evalMKey y n i m
  | 0,i,m,_=>rfl
  | n+1,i,m,h=>by
    simp only [secondKeySupport,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [evalMKey,evalMKey,secondKey_support_eval_agree S x y hxy n (i+1) (m/64) h.2]
    rcases h.1 with h0|hi
    · rw [h0,pow_zero,pow_zero]
    · rw [hxy i hi]

theorem secondRow_support_eval_agree (S:Finset ℕ) (x y:ℕ→E) (hxy:∀ j∈S,x j=y j) (n:ℕ):∀ p:RP,
    secondRowSupport S n p=true→evalR n x p=evalR n y p
  | [],_=>rfl
  | (m,c)::p,h=>by
    simp only [secondRowSupport,List.all_cons,Bool.and_eq_true] at h
    rw [evalR,evalR,secondKey_support_eval_agree S x y hxy n 0 m h.1,secondRow_support_eval_agree S x y hxy n p h.2]

/-- Original residual obstruction after constant pivots: a checked nonzero
coefficient in the actual surviving coordinates precludes all original
independent labels from living in that generated field. -/
theorem secondResidual_rank_excluded {k l:ℕ} (a:Fin l→E) (z:Fin k→E)
    (ha:AlgebraicIndependent ℚ a) (hrec:∀ j,a j∈IntermediateField.adjoin ℚ (Set.range z))
    (hsize:k≤l) (S:Finset ℕ) (idx:ℕ→Fin k) (x:ℕ→E) (hxy:∀ j∈S,(z∘idx) j=x j)
    (n:ℕ) (p:RP) (hs:secondRowSupport S n p=true) (hzero:evalR n x p=0)
    (d:Fin k→₀ℕ) (hnz:secondResidualCoeff idx n d p≠0):False:=by
  let P:=secondResidualPoly idx n p
  have hp:P≠0:=by
    intro h
    apply hnz
    rw [←secondResidual_coeff idx n d p]
    change P.coeff d=0
    rw [h]
    simp
  have he:MvPolynomial.aeval z P=0:=by
    change MvPolynomial.aeval z (secondResidualPoly idx n p)=0
    rw [secondResidual_eval idx z n p,secondRow_support_eval_agree S (z∘idx) x hxy n p hs]
    exact hzero
  exact secondChart_relation_contradiction a z ha hrec hsize P hp he

#print axioms secondResidual_coeff
#print axioms secondResidual_eval
#print axioms secondResidual_rank_excluded
end
end MultiplicationBudget.BReflection.QuarterRank
