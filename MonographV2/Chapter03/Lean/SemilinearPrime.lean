import OriginalLocalLength
import BReflection.InvolutionParity
open scoped BigOperators
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {A C:Type} [CommRing A] [CommRing C] [Algebra A C]
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- The actual automorphism of the base preserves its chosen prime and
acts trivially on the residue quotient, without fixing its uniformizer. -/
def BaseResidueFixed (α:A≃+*A) (p:Ideal A) : Prop :=
  ∀ a, Ideal.Quotient.mk p (α a)=Ideal.Quotient.mk p a

lemma base_comap (α:A≃+*A) (p:Ideal A) (hp:BaseResidueFixed α p) :
    p.comap α.toRingHom=p := by
  ext a
  rw [Ideal.mem_comap,←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem]
  exact iff_of_eq (congrArg (fun x:A ⧸ p=>x=0) (hp a))

lemma base_map (α:A≃+*A) (p:Ideal A) (hp:BaseResidueFixed α p) :
    p.map α.toRingHom=p := by
  calc
    _ = (p.comap α.toRingHom).map α.toRingHom := congrArg (Ideal.map α.toRingHom) (base_comap α p hp).symm
    _ = p := Ideal.map_comap_of_surjective α.toRingHom α.surjective p

def CommutesBase (α:A≃+*A) (g:C≃+*C) : Prop :=
  g.toRingHom.comp (algebraMap A C)=(algebraMap A C).comp α.toRingHom

lemma commutes_apply {α:A≃+*A} {g:C≃+*C} (h:CommutesBase α g) (a:A) :
    g (algebraMap A C a)=algebraMap A C (α a) :=
  DFunLike.congr_fun h a

lemma idealMap_base (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (p:Ideal A) (hp:BaseResidueFixed α p) :
    (p.map (algebraMap A C)).map g.toRingHom=p.map (algebraMap A C) := by
  rw [Ideal.map_map,hc,←Ideal.map_map,base_map α p hp]

/-- True semilinear map on every prime above the invariant base prime. -/
def primeAction (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (p:Ideal A) [p.IsPrime] (hp:BaseResidueFixed α p)
    (q:p.primesOver C) : p.primesOver C :=
  ⟨q.val.map g.toRingHom,by
    have hq : q.val.IsPrime := q.property.1
    have ho : q.val.LiesOver p := q.property.2
    refine ⟨Ideal.map_isPrime_of_equiv g,⟨?_⟩⟩
    have h : (q.val.map g.toRingHom).comap (algebraMap A C) = p := by
      apply_fun Ideal.comap α.toRingHom using ((α.idealComapOrderIso).injective)
      rw [Ideal.comap_comap,←hc,←Ideal.comap_comap,
        Ideal.comap_map_of_bijective _ g.bijective,←Ideal.under,←ho.over,base_comap α p hp]
    exact h.symm⟩

lemma primeAction_involutive (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (p:Ideal A) [p.IsPrime] (hp:BaseResidueFixed α p) (hg:Function.Involutive g) :
    Function.Involutive (primeAction α g hc p hp) := by
  intro q
  apply Subtype.ext
  change (q.val.map g.toRingHom).map g.toRingHom=q.val
  rw [Ideal.map_map]
  have h:g.toRingHom.comp g.toRingHom=RingHom.id C := by ext x;exact hg x
  rw [h,Ideal.map_id]

def idealMapEquiv (g:C≃+*C) : Ideal C ≃* Ideal C where
  toEquiv:=g.idealComapOrderIso.symm.toEquiv
  map_mul' I J:=Ideal.map_mul g.toRingHom I J

lemma ramification_preserved [IsDedekindDomain C] (α:A≃+*A) (g:C≃+*C)
    (hc:CommutesBase α g) (p:Ideal A) [p.IsPrime] (hp:BaseResidueFixed α p)
    (hn:p.map (algebraMap A C)≠⊥) (q:p.primesOver C) :
    (primeAction α g hc p hp q).val.ramificationIdx A=q.val.ramificationIdx A := by
  let _:=q.property.1
  let _:=q.property.2
  let _ := (primeAction α g hc p hp q).property.1
  let _ := (primeAction α g hc p hp q).property.2
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p _ hn,
      Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p q.val hn]
  have h := multiplicity_map_eq (idealMapEquiv g) (a:=q.val) (b:=p.map (algebraMap A C))
  change multiplicity (q.val.map g.toRingHom) ((p.map (algebraMap A C)).map g.toRingHom)=_ at h
  rw [idealMap_base α g hc p hp] at h
  exact h

#print axioms primeAction_involutive
#print axioms ramification_preserved
end
end MultiplicationBudget.BReflection.Semilinear
