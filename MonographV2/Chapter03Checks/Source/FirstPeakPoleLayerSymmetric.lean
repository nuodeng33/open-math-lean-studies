import FirstPeakPoleLayerProgram
import FirstPoleBase
import Mathlib.Algebra.Polynomial.Inductions

/-! Symmetric first differences over the valuation ring. Division by the polynomial variable precedes specialization, even when the actual odd label is not a unit. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

def symmSlope (a : A) (p : A[X]) :=
  algebraMap ℚ A (1/2)*(p.divX.eval a+p.divX.eval (-a))

theorem half_identity (A : Type) [CommRing A] [Algebra ℚ A] :
    2*algebraMap ℚ A (1/2)=1 := by
  rw [←show algebraMap ℚ A 2=(2:A) by rw [map_ofNat],←map_mul]
  norm_num

theorem slope_value (a : A) (p : A[X]) :
    2*a*symmSlope a p=p.eval a-p.eval (-a) := by
  have e (b : A) : p.eval b=p.divX.eval b*b+p.coeff 0 := by
    have h := congrArg (fun f : A[X] => f.eval b) (divX_mul_X_add p)
    simpa only [eval_add,eval_mul,eval_C,eval_X] using h.symm
  rw [symmSlope,e a,e (-a)]
  linear_combination a*(p.divX.eval a+p.divX.eval (-a))*half_identity A

theorem slope_map (φ : A →ₐ[ℚ] B) (a : A) (p : A[X]) :
    φ (symmSlope a p)=symmSlope (φ a) (p.map φ.toRingHom) := by
  have h : (p.map φ.toRingHom).divX=p.divX.map φ.toRingHom := by
    ext
    rw [coeff_divX,coeff_map,coeff_map,coeff_divX]
  have e (b : A) : φ (p.divX.eval b)=(p.divX.map φ.toRingHom).eval (φ b) := by
    exact (eval_map_apply (p:=p.divX) φ.toRingHom b).symm
  rw [symmSlope,symmSlope,h,map_mul,map_add,φ.commutes,e,e,map_neg]

theorem slope_line (a t : A) (p : A[X]) (e : p.eval (-a)=p.eval a) :
    symmSlope a (C t*X*p)=t*p.eval a := by
  have x : (X*p).divX=p := by ext;rw [coeff_divX,coeff_X_mul]
  rw [symmSlope,mul_assoc,divX_C_mul,x,eval_mul,eval_mul,eval_C,eval_C,e]
  linear_combination (t*p.eval a)*half_identity A

#print axioms slope_value
#print axioms slope_map
#print axioms slope_line
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
