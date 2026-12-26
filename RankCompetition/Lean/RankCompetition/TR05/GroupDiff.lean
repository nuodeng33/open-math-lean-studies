module

public import RankCompetition.TR05.GroupJoin
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Derivatives along affine lines in a product chart. The first derivative
in a moving direction has two terms, one of them a mixed second derivative.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Chart
variable {K Q : Type*} (C : Chart K Q)

theorem line (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t*y) y 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const y).const_add x

theorem m_line (S : Finset K) (x z : K → ℝ) :
    HasDerivAt (fun t : ℝ => m S (x+t • z)) (d S x z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u:=S) (f:=fun i t => x i + t*z i)
    (f':=z) (fun i _ => line (x i) (z i))
  simpa only [m,d,mul_zero,zero_mul,add_zero,smul_eq_mul,mul_comm,
    Pi.add_apply,Pi.smul_apply] using h

theorem val_line (x z : K → ℝ) (q : Q) :
    HasDerivAt (fun t : ℝ => C.val (x+t • z) q) (C.der x z q) 0 :=
  m_line _ _ _

theorem der_line (x y z w : K → ℝ) (q : Q) :
    HasDerivAt (fun t : ℝ => C.der (x+t • z) (y+t • w) q)
      (C.der x w q + C.hess x y z q) 0 := by
  let S := C.mask q
  have h := HasDerivAt.fun_sum (u:=S)
    (A:=fun i (t : ℝ) => (y i + t*w i) * m (S.erase i) (x+t • z))
    (A':=fun i => w i * m (S.erase i) x + y i * d (S.erase i) x z)
    (fun i _ => by simpa using (line (y i) (w i)).fun_mul (m_line (S.erase i) x z))
  simpa only [S,der_apply,d,hess,dd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib] using h

end Chart
end RankCompetition.TR05.Group
