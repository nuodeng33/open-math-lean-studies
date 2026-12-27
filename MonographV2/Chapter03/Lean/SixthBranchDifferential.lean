import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ApplyFun

/-! A Jacobian test over dual numbers. The coefficient ring is left arbitrary
so that coefficients may already be power series. Only their residues enter
the test, and a nonzero tangent can be excluded by row operations in any
rational algebra. -/
namespace MF25.ReflectionSixthPacket.Lift
open MvPolynomial TrivSqZeroExt
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
variable {K R : Type} [Field K] [CommRing R] {n : ℕ}

def jet (x v : K) : DualNumber K := (x,v)
def along (x v : Fin n → K) (i : Fin n) := jet (x i) (v i)

def scalar (f : R →+* K) : R →+* DualNumber K :=
  (algebraMap K (DualNumber K)).comp f

theorem expansion (f : R →+* K) (x v : Fin n → K) (p : MvPolynomial (Fin n) R) :
    eval₂Hom (scalar f) (along x v) p =
      jet (eval₂Hom f x p) (∑ i, eval₂Hom f x (pderiv i p) * v i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [eval₂Hom_C,pderiv_C,map_zero,zero_mul,Finset.sum_const_zero]
    rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
    rfl
  | mul_X p j hp =>
    simp only [map_mul,eval₂Hom_X',hp,pderiv_mul,pderiv_X,map_add,add_mul,
      Finset.sum_add_distrib]
    apply TrivSqZeroExt.ext
    · rfl
    rw [DualNumber.snd_mul]
    simp only [jet,along,fst_mk,snd_mk,Finset.sum_mul]
    have one : (∑ i, eval₂Hom f x p * eval₂Hom f x (Pi.single (M := fun _ : Fin n => MvPolynomial (Fin n) R) i 1 j) * v i) =
        eval₂Hom f x p * v j := by
      simp [Pi.single_apply,apply_ite]
    rw [one,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

def matrix (f : R →+* K) (p : Fin n → MvPolynomial (Fin n) R) (x : Fin n → K) :
    Matrix (Fin n) (Fin n) K := fun i j => eval₂Hom f x (pderiv j (p i))

theorem simple_of_dual (f : R →+* K) (p : Fin n → MvPolynomial (Fin n) R) (x : Fin n → K)
    (solved : ∀ i, eval₂Hom f x (p i) = 0)
    (rigid : ∀ v, (∀ i, eval₂Hom (scalar f) (along x v) (p i)=0) → v=0) :
    (matrix f p x).det ≠ 0 := by
  have inj : Function.Injective (matrix f p x).mulVec := by
    intro u v h
    apply sub_eq_zero.mp
    apply rigid
    intro i
    have hv := congrFun ((matrix f p x).mulVec_sub u v) i
    rw [h,sub_self,Pi.zero_apply] at hv
    rw [expansion,solved]
    change jet 0 ((matrix f p x).mulVec (u-v) i) = 0
    rw [hv]
    rfl
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero

theorem compare_coeff (x : Fin n → K) (p : MvPolynomial (Fin n) K⟦X⟧) :
    PowerSeries.constantCoeff (eval (PowerSeries.C ∘ x) p) =
      eval₂Hom PowerSeries.constantCoeff x p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [eval_C,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,eval_X,Function.comp_apply,PowerSeries.constantCoeff_C,
      map_mul,eval₂Hom_X',hp]

#print axioms expansion
#print axioms simple_of_dual
#print axioms compare_coeff
end
end MF25.ReflectionSixthPacket.Lift
