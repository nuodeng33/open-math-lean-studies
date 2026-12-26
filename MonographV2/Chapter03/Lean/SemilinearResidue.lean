import SemilinearPrime
import Mathlib.RingTheory.Finiteness.Quotient
open scoped BigOperators
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {A C:Type} [CommRing A] [CommRing C] [Algebra A C]
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- The genuine residue-quotient map is base-linear because the base
automorphism acts identically modulo p, not because it fixes A. -/
def residueEquiv (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (p:Ideal A) (hp:BaseResidueFixed α p)
    (q q':Ideal C) [q.LiesOver p] [q'.LiesOver p] (he:q'=q.map g.toRingHom) :
    (C ⧸ q) ≃ₐ[A ⧸ p] (C ⧸ q') :=
  AlgEquiv.ofCommutes (Ideal.quotientEquiv q q' g he) (by
    intro a
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk q' (g (algebraMap A C a)) = Ideal.Quotient.mk q' (algebraMap A C a)
    rw [commutes_apply hc]
    change algebraMap (A ⧸ p) (C ⧸ q') (Ideal.Quotient.mk p (α a)) =
      algebraMap (A ⧸ p) (C ⧸ q') (Ideal.Quotient.mk p a)
    rw [hp])

lemma residueEquiv_mk (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (p:Ideal A) (hp:BaseResidueFixed α p)
    (q q':Ideal C) [q.LiesOver p] [q'.LiesOver p] (he:q'=q.map g.toRingHom) (x:C) :
    residueEquiv α g hc p hp q q' he (Ideal.Quotient.mk q x)=Ideal.Quotient.mk q' (g x) := rfl

lemma residueEquiv_involutive (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (p:Ideal A) (hp:BaseResidueFixed α p)
    (q:Ideal C) [q.LiesOver p] (he:q=q.map g.toRingHom) (hg:Function.Involutive g) :
    Function.Involutive (residueEquiv α g hc p hp q q he) := by
  intro a
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
  rw [residueEquiv_mk,residueEquiv_mk,hg]

variable [Algebra.IsIntegral A C]
lemma inertia_preserved (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (p:Ideal A) [p.IsMaximal] (hp:BaseResidueFixed α p)
    (q:p.primesOver C) :
    (primeAction α g hc p hp q).val.inertiaDeg A=q.val.inertiaDeg A := by
  let q':=primeAction α g hc p hp q
  let _:=q.property.1
  let _:=q.property.2
  let _:=q'.property.1
  let _:=q'.property.2
  let : q.val.IsMaximal:=Ideal.IsMaximal.of_liesOver_isMaximal q.val p
  let : q'.val.IsMaximal:=Ideal.IsMaximal.of_liesOver_isMaximal q'.val p
  rw [Ideal.inertiaDeg_eq_of_isMaximal p q'.val,Ideal.inertiaDeg_eq_of_isMaximal p q.val]
  exact (residueEquiv α g hc p hp q.val q'.val rfl).toLinearEquiv.finrank_eq.symm

def fixedResidueAuto (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (p:Ideal A) [p.IsMaximal] (hp:BaseResidueFixed α p) (q:p.primesOver C)
    (hfix:primeAction α g hc p hp q=q) :
    letI : q.val.LiesOver p:=q.property.2
    (C ⧸ q.val) ≃ₐ[A ⧸ p] (C ⧸ q.val) := by
  letI : q.val.LiesOver p:=q.property.2
  exact residueEquiv α g hc p hp q.val q.val (congrArg Subtype.val hfix).symm

lemma fixed_nontrivial_even [Module.Finite A C] (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (p:Ideal A) [p.IsMaximal] (hp:BaseResidueFixed α p) (hg:Function.Involutive g)
    (q:p.primesOver C) (hfix:primeAction α g hc p hp q=q)
    (hne:fixedResidueAuto α g hc p hp q hfix≠1) : Even (q.val.ramificationIdx A*q.val.inertiaDeg A) := by
  let _:=q.property.1
  let _:=q.property.2
  let : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.val p
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Field (C ⧸ q.val) := Ideal.Quotient.field q.val
  have he : Even (Module.finrank (A ⧸ p) (C ⧸ q.val)) := by
    apply MultiplicationBudget.BReflection.involution_even_residue (fixedResidueAuto α g hc p hp q hfix)
    · exact residueEquiv_involutive α g hc p hp q.val _ hg
    · exact hne
  rw [←Ideal.inertiaDeg_eq_of_isMaximal p q.val] at he
  exact he.mul_left _

#print axioms residueEquiv
#print axioms inertia_preserved
#print axioms fixed_nontrivial_even
end
end MultiplicationBudget.BReflection.Semilinear
