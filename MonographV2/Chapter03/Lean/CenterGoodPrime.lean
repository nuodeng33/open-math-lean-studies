import ClosureToLocal
import SemilinearResidue
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option linter.style.haveILetI false
variable {A R F:Type} [CommRing A] [CommRing R] [Field F]
  [Algebra A R] [Algebra A F] [Algebra R F] [IsScalarTower A R F]
  [IsFractionRing R F] [IsIntegrallyClosed R] [IsLocalRing R]
local notation "C" => integralClosure A F

theorem center_good_prime (α:A≃+*A) (g:C≃+*C) (G:R≃+*R)
    (hc:CommutesBase α g)
    (p:Ideal A) [p.IsMaximal] (hp:BaseResidueFixed α p)
    (q:p.primesOver C) (hq:q.val=centerPrime A R F)
    (hcomm:∀ x:C,closureToLocal (R:=R) (g x)=G (closureToLocal (R:=R) x))
    (hres:∀ x:R,IsLocalRing.residue R (G x)=IsLocalRing.residue R x) :
    ∃ hfix:primeAction α g hc p hp q=q, fixedResidueAuto α g hc p hp q hfix=1 := by
  letI := q.property.1
  letI := q.property.2
  have H : q.val.comap g.toRingHom=q.val := by
    ext x
    change g x∈q.val ↔ x∈q.val
    rw [hq]
    change closureToLocal (R:=R) (g x)∈IsLocalRing.maximalIdeal R ↔
      closureToLocal (R:=R) x∈IsLocalRing.maximalIdeal R
    rw [hcomm,IsLocalRing.mem_maximalIdeal,IsLocalRing.mem_maximalIdeal]
    exact not_congr (isUnit_map_iff G _)
  have HH : q.val.map g.toRingHom=q.val := by
    calc
      _ = (q.val.comap g.toRingHom).map g.toRingHom := congrArg (Ideal.map g.toRingHom) H.symm
      _ = q.val := Ideal.map_comap_of_surjective g.toRingHom g.surjective q.val
  have hfix:primeAction α g hc p hp q=q := Subtype.ext HH
  refine ⟨hfix,?_⟩
  apply AlgEquiv.ext
  intro a
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk q.val (g x)=Ideal.Quotient.mk q.val x
  apply Ideal.Quotient.eq.mpr
  rw [hq]
  change closureToLocal (R:=R) (g x-x)∈IsLocalRing.maximalIdeal R
  rw [map_sub,hcomm,←IsLocalRing.residue_eq_zero_iff, map_sub,hres,sub_self]

#print axioms center_good_prime
end
end MultiplicationBudget.BReflection.Semilinear
