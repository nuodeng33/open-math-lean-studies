import SecondFiniteBiJetSound
import SecondFiniteScaleLift

namespace MultiplicationBudget.BReflection.Semilinear
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 1000000
variable {E:Type} [CommRing E]

/-- The genuine independent outer and inner square-zero directions. -/
def finiteBiFirst : DualNumber (DualNumber E):=DualNumber.eps
def finiteBiSecond : DualNumber (DualNumber E):=
  (TrivSqZeroExt.inlHom (DualNumber E) (DualNumber E)) (DualNumber.eps : DualNumber E)
def finiteBiScalar : E→+*DualNumber (DualNumber E):=
  (TrivSqZeroExt.inlHom (DualNumber E) (DualNumber E)).comp (TrivSqZeroExt.inlHom E E)

theorem finiteBiFirst_sq : (finiteBiFirst (E:=E))^2=0:=by
  exact DualNumber.eps_pow_two
theorem finiteBiSecond_sq : (finiteBiSecond (E:=E))^2=0:=by
  rw [finiteBiSecond,←map_pow,DualNumber.eps_pow_two,map_zero]

private theorem finiteBiScalar_first (x:E):finiteBiScalar x*(finiteBiFirst (E:=E))=
    TrivSqZeroExt.inr (TrivSqZeroExt.inl x):=by
  simp only [finiteBiScalar,finiteBiFirst,DualNumber.eps,RingHom.comp_apply,
    TrivSqZeroExt.inlHom_apply,TrivSqZeroExt.inl_mul_inr,smul_eq_mul,mul_one]
private theorem finiteBiScalar_second (x:E):finiteBiScalar x*(finiteBiSecond (E:=E))=
    TrivSqZeroExt.inl (TrivSqZeroExt.inr x):=by
  rw [finiteBiScalar,finiteBiSecond,RingHom.comp_apply,←map_mul]
  simp only [TrivSqZeroExt.inlHom_apply,DualNumber.eps,TrivSqZeroExt.inl_mul_inr,smul_eq_mul,mul_one]
private theorem finiteBiScalar_mixed (x:E):finiteBiScalar x*(finiteBiFirst (E:=E))*(finiteBiSecond (E:=E))=
    TrivSqZeroExt.inr (TrivSqZeroExt.inr x):=by
  rw [@mul_right_comm (DualNumber (DualNumber E)) (inferInstanceAs (CommSemigroup (DualNumber (DualNumber E))))
    (finiteBiScalar x) finiteBiFirst finiteBiSecond,finiteBiScalar_second]
  simp only [finiteBiFirst,DualNumber.eps,TrivSqZeroExt.inl_mul_inr,smul_eq_mul,mul_one]

/-- The exact graph has marker indices 43 and 44. All actual independent
scalars, including the genuine Y0 and Y4, remain in their own slots. -/
def finiteBiLabels (x:ℕ→E) (j:ℕ):DualNumber (DualNumber E):=
  if j=43 then finiteBiFirst else if j=44 then finiteBiSecond else finiteBiScalar (x j)
def finiteBiPlain (x:ℕ→E) (j:ℕ):E:=if j=43∨j=44 then 1 else x j

theorem finiteBiLabels_first (x:ℕ→E):(finiteBiLabels x 43)^2=0:=by
  simpa only [finiteBiLabels,ite_true] using (finiteBiFirst_sq (E:=E))
theorem finiteBiLabels_second (x:ℕ→E):(finiteBiLabels x 44)^2=0:=by
  simpa only [finiteBiLabels,show ¬(44:ℕ)=43 by decide,ite_false,ite_true] using (finiteBiSecond_sq (E:=E))

/-- Homogeneous monomials in the actual dual-number data are exactly this
product of the independent markers and scalar embedding. -/
theorem finiteJetMonomial_bi (j:ℕ) (x:E):finiteJetMonomial j x=
    finiteBiScalar x*(finiteBiFirst (E:=E))^(j%2)*(finiteBiSecond (E:=E))^(j/2%2):=by
  have hc:j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases hc with h0|h1|h2|h3
  · have h:j%2=0:=by omega
    have h':j/2%2=0:=by omega
    rw [finiteJetMonomial,h0,h,h',pow_zero,pow_zero,mul_one,mul_one]
    rfl
  · have h:j%2=1:=by omega
    have h':j/2%2=0:=by omega
    rw [finiteJetMonomial,h1,h,h',pow_one,pow_zero,mul_one]
    exact (finiteBiScalar_first x).symm
  · have h:j%2=0:=by omega
    have h':j/2%2=1:=by omega
    rw [finiteJetMonomial,h2,h,h',pow_zero,pow_one,mul_one]
    exact (finiteBiScalar_second x).symm
  · have h:j%2=1:=by omega
    have h':j/2%2=1:=by omega
    rw [finiteJetMonomial,h3,h,h',pow_one,pow_one]
    exact (finiteBiScalar_mixed x).symm

/-- Degree in a marker, traversing the exact same radix-64 digits as
`evalMKey`. No expansion of the retained polynomial is needed. -/
def finiteBiDegree (slot:ℕ):ℕ→ℕ→ℕ→ℕ
  | 0,_,_=>0
  | n+1,i,k=>(if i=slot then k%64 else 0)+finiteBiDegree slot n (i+1) (k/64)

theorem finiteBi_evalMKey_split (x:ℕ→E):∀ n i k,
    evalMKey (finiteBiLabels x) n i k=
      finiteBiScalar (evalMKey (finiteBiPlain x) n i k)*
      (finiteBiFirst (E:=E))^(finiteBiDegree 43 n i k)*
      (finiteBiSecond (E:=E))^(finiteBiDegree 44 n i k)
  | 0,i,k=>by simp [evalMKey,finiteBiDegree]
  | n+1,i,k=>by
    rw [evalMKey,evalMKey,finiteBi_evalMKey_split x n (i+1) (k/64),finiteBiDegree,finiteBiDegree]
    by_cases h1:i=43
    · subst i
      simp only [finiteBiLabels,finiteBiPlain,ite_true,show ¬(43:ℕ)=44 by decide,ite_false,true_or,
        one_pow,one_mul,zero_add,pow_add]
      ring
    · by_cases h2:i=44
      · subst i
        simp only [finiteBiLabels,finiteBiPlain,show ¬(44:ℕ)=43 by decide,ite_false,ite_true,
          false_or,one_pow,one_mul,zero_add,pow_add]
        ring
      · simp only [finiteBiLabels,finiteBiPlain,h1,h2,ite_false,or_self,zero_add,map_mul,map_pow]
        ring

#print axioms finiteBiFirst_sq
#print axioms finiteBiSecond_sq
#print axioms finiteJetMonomial_bi
#print axioms finiteBi_evalMKey_split
end
end MultiplicationBudget.BReflection.Semilinear
