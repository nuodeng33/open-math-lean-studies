import ActualPencilSign
import BReflection.ThreeMapDominance
import BQuarterActualLink.HDegreeBridge
import Mathlib.RingTheory.Localization.Algebra
open Polynomial
namespace MultiplicationBudget.BReflection.Semilinear
open MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

abbrev P31 := P 31
abbrev PolySource := P31[X]
def familyCoeffSub (f:Fin 31→PolySource) : P31→+*PolySource :=
  (MvPolynomial.aeval f).toRingHom
def familyPolySub (f:Fin 31→PolySource) : PolySource→+*PolySource :=
  Polynomial.eval₂RingHom (familyCoeffSub f) X
def familySpecial (f:Fin 31→PolySource) : P31→+*P31 :=
  (MvPolynomial.aeval (fun i=>(f i).eval 0)).toRingHom

lemma coeffSub_special (f:Fin 31→PolySource) :
    (evalRingHom 0).comp (familyCoeffSub f)=familySpecial f := by
  let ev : PolySource→ₐ[ℚ] P31 := (Polynomial.aeval (0:P31)).restrictScalars ℚ
  have h : ev.comp (MvPolynomial.aeval f)=MvPolynomial.aeval (fun i=>(f i).eval 0) := by
    ext i
    simp [ev]
  exact congrArg AlgHom.toRingHom h

lemma polySub_X (f:Fin 31→PolySource) : familyPolySub f X=X := by simp [familyPolySub]
lemma polySub_C (f:Fin 31→PolySource) (p:P31) : familyPolySub f (C p)=familyCoeffSub f p := by simp [familyPolySub]

lemma polySub_special (f:Fin 31→PolySource) :
    (evalRingHom 0).comp (familyPolySub f)=(familySpecial f).comp (evalRingHom 0) := by
  apply Polynomial.ringHom_ext
  · intro a
    change (familyPolySub f (C a)).eval 0=familySpecial f ((C a).eval 0)
    rw [polySub_C,eval_C]
    exact DFunLike.congr_fun (coeffSub_special f) a
  · change (familyPolySub f X).eval 0=familySpecial f ((X:PolySource).eval 0)
    rw [polySub_X,eval_X,map_zero]

lemma polySub_injective (f:Fin 31→PolySource) (hf:Function.Injective (familySpecial f)) :
    Function.Injective (familyPolySub f) := by
  apply (injective_iff_map_eq_zero _).2
  have h : ∀ d:ℕ, ∀ p:PolySource, p.natDegree=d→familyPolySub f p=0→p=0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p hd hp
      by_contra hn
      have h0 := DFunLike.congr_fun (polySub_special f) p
      change (familyPolySub f p).eval 0=familySpecial f (p.eval 0) at h0
      rw [hp,eval_zero] at h0
      have hc : p.coeff 0=0 := by
        rw [coeff_zero_eq_eval_zero]
        apply hf
        rw [map_zero,←h0]
      have hdpos : 0<p.natDegree := by
        by_contra hh
        have := coeff_natDegree (p:=p)
        rw [show p.natDegree=0 by omega,hc] at this
        exact hn (leadingCoeff_eq_zero.mp this.symm)
      have hdiv : p=X*p.divX := by
        have hz:=X_mul_divX_add p
        rw [hc,C_0,add_zero] at hz
        exact hz.symm
      have hz : familyPolySub f p.divX=0 := by
        have he:=congrArg (familyPolySub f) hdiv
        rw [hp,map_mul,polySub_X] at he
        exact (mul_eq_zero.mp he.symm).resolve_left X_ne_zero
      have hlt : p.divX.natDegree<d := by
        rw [natDegree_divX_eq_natDegree_tsub_one,←hd]
        omega
      rw [hdiv,ih _ hlt _ rfl hz,mul_zero] at hn
      exact hn rfl
  exact fun p hp=>h p.natDegree p rfl hp

def familyOne : Fin 31→PolySource := family₁ (MvPolynomial.X : Fin 31→P31)
def familyTwo : Fin 31→PolySource := family₂ (MvPolynomial.X : Fin 31→P31)

lemma familyOne_injective : Function.Injective (familyPolySub familyOne) := by
  apply polySub_injective
  change Function.Injective (MvPolynomial.aeval (fun i=>(familyOne i).eval 0) : P31→ₐ[ℚ] P31)
  have he : (fun i=>(familyOne i).eval 0)=actualG0Family := by
    funext i
    exact first_special _ _
  rw [he]
  exact (algebraicIndependent_iff_injective_aeval.1 actualG0_independent)
lemma familyTwo_injective : Function.Injective (familyPolySub familyTwo) := by
  apply polySub_injective
  change Function.Injective (MvPolynomial.aeval (fun i=>(familyTwo i).eval 0) : P31→ₐ[ℚ] P31)
  have he : (fun i=>(familyTwo i).eval 0)=MF25.BQuarterTwist.actualHFamily := by
    funext i
    exact second_special _ _
  rw [he]
  exact (algebraicIndependent_iff_injective_aeval.1 MF25.BQuarterTwist.actualH_independent)

#print axioms familyOne_injective
#print axioms familyTwo_injective
end
end MultiplicationBudget.BReflection.Semilinear
