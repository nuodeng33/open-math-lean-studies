import SecondFiniteBiJetCoeff
import SecondFiniteProjectedData

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.BRowBridge
noncomputable section
variable {E:Type} [CommRing E]
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T
set_option maxHeartbeats 900000

/-- Multiplication by the true first marker moves the second scalar
component into the mixed component; no homogeneous hypothesis on z is needed. -/
theorem finiteBiPick3_first_mul (z:DualNumber (DualNumber E)):
    finiteScalePick 3 (finiteBiFirst*z)=finiteScalePick 2 z:=by
  simp only [finiteScalePick,finiteBiFirst,DualNumber.snd_mul,DualNumber.fst_eps,DualNumber.snd_eps,
    zero_mul,one_mul,zero_add]

theorem finiteBiPick3_second_mul (z:DualNumber (DualNumber E)):
    finiteScalePick 3 (finiteBiSecond*z)=finiteScalePick 1 z:=by
  simp only [finiteScalePick,finiteBiSecond,TrivSqZeroExt.inlHom_apply,DualNumber.snd_mul,
    TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,DualNumber.fst_eps,DualNumber.snd_eps,
    zero_mul,one_mul,zero_add,add_zero]

theorem finiteBiPick3_scalar_mul (a:E) (z:DualNumber (DualNumber E)):
    finiteScalePick 3 (finiteBiScalar a*z)=a*finiteScalePick 3 z:=by
  simp only [finiteScalePick,finiteBiScalar,RingHom.comp_apply,TrivSqZeroExt.inlHom_apply,
    DualNumber.snd_mul,TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,zero_mul,add_zero]

theorem finiteBiPick3_sub (u z:DualNumber (DualNumber E)):
    finiteScalePick 3 (u-z)=finiteScalePick 3 u-finiteScalePick 3 z:=by rfl

theorem finiteBiPick3_add (u z:DualNumber (DualNumber E)):
    finiteScalePick 3 (u+z)=finiteScalePick 3 u+finiteScalePick 3 z:=by rfl

variable [Algebra ℚ E]

/-- Literal row corrections in the original `proj`: the mixed row stays
zero after subtracting 1/4 or 1/8 of the two actual adjacent row products. -/
theorem finiteBi_original_correction (a b:E) (c:ℚ)
    (u z₁ z₂:DualNumber (DualNumber E))
    (hu:finiteScalePick 3 u=0) (h₁:finiteScalePick 2 z₁=0) (h₂:finiteScalePick 1 z₂=0):
    finiteScalePick 3 (u-algebraMap ℚ (DualNumber (DualNumber E)) c*
      (finiteJetMonomial 29 a*z₁+finiteJetMonomial 30 b*z₂))=0:=by
  have hrat:algebraMap ℚ (DualNumber (DualNumber E)) c=finiteBiScalar (algebraMap ℚ E c):=
    congrArg (fun g:ℚ→+*DualNumber (DualNumber E)=>g c)
      (RingHom.ext_rat (algebraMap ℚ (DualNumber (DualNumber E))) ((finiteBiScalar (E:=E)).comp (algebraMap ℚ E)))
  rw [finiteBiPick3_sub,hrat,finiteBiPick3_scalar_mul,finiteBiPick3_add,hu]
  have hA:finiteJetMonomial 29 a=finiteBiScalar a*finiteBiFirst:=by
    rw [finiteJetMonomial_bi];norm_num
  have hB:finiteJetMonomial 30 b=finiteBiScalar b*finiteBiSecond:=by
    rw [finiteJetMonomial_bi];norm_num
  rw [hA,hB,mul_assoc,mul_assoc,finiteBiPick3_scalar_mul,finiteBiPick3_scalar_mul,
    finiteBiPick3_first_mul,finiteBiPick3_second_mul,h₁,h₂]
  simp

#print axioms finiteBiPick3_first_mul
#print axioms finiteBiPick3_second_mul
#print axioms finiteBi_original_correction
end
end MultiplicationBudget.BReflection.Semilinear
