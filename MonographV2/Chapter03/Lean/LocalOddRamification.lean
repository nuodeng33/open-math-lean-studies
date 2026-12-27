import LocalInertia
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
variable {A C:Type} [CommRing A] [CommRing C] [Algebra A C]
  [IsDedekindDomain C] [Algebra.IsIntegral A C] [FaithfulSMul A C]

theorem fixed_ramification_data (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (hg:Function.Involutive g) (p:Ideal A) [p.IsMaximal] (hp:BaseResidueFixed α p)
    (τ:A) (hτ:τ≠0) (hspan:p=Ideal.span {τ}) (hsign:α τ= -τ)
    (hchar:(-1:A⧸p)≠1)
    (q:p.primesOver C) (hfix:primeAction α g hc p hp q=q)
    (hgood:fixedResidueAuto α g hc p hp q hfix=1) :
    letI := q.property.1
    let R := Localization.AtPrime q.val
    let G := localSign g q.val (congrArg Subtype.val hfix)
    Odd (q.val.ramificationIdx A) ∧
       ∃ (π:R) (u:Rˣ), Irreducible π ∧ G π=u*π ∧ IsLocalRing.residue R u = -1 := by
  letI := q.property.1
  letI := q.property.2
  letI : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.val p
  have hp0:p≠⊥:=by
    intro H
    exact hτ (Ideal.span_singleton_eq_bot.mp (hspan.symm.trans H))
  have hq0:q.val≠⊥:=ne_bot_of_le_ne_bot (Ideal.map_ne_bot_of_ne_bot hp0)
    (Ideal.map_le_of_le_comap (q.val.over_def p).le)
  let R:=Localization.AtPrime q.val
  letI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hq0 R
  have hqfix:q.val.map g.toRingHom=q.val := congrArg Subtype.val hfix
  let G:=localSign g q.val hqfix
  have hI : Function.Involutive G:=localSign_involutive _ _ _ hg
  have hr : ∀ x,IsLocalRing.residue R (G x)=IsLocalRing.residue R x :=
    fixedLocal_residue α g hc p hp q hfix hgood
  have hRchar : (-1:IsLocalRing.ResidueField R)≠1 := by
    letI : Field (A⧸p) := Ideal.Quotient.field p
    letI : Field (C⧸q.val) := Ideal.Quotient.field q.val
    intro H
    change (-1:R⧸IsLocalRing.maximalIdeal R)=1 at H
    let e:=IsLocalization.AtPrime.equivQuotMaximalIdeal q.val R
    have H' : (-1:C⧸q.val)=1:= e.injective (by simpa only [map_neg,map_one] using H)
    apply hchar
    apply (algebraMap (A⧸p) (C⧸q.val)).injective
    simpa only [map_neg,map_one] using H'
  let t : R := algebraMap A R τ
  have ht:t≠0:=by
    have hA:Function.Injective (algebraMap A C):=FaithfulSMul.algebraMap_injective A C
    have hC:Function.Injective (algebraMap C R):=
      IsLocalization.injective R q.val.primeCompl_le_nonZeroDivisors
    change algebraMap A R τ ≠ 0
    rw [IsScalarTower.algebraMap_apply A C R,map_ne_zero_iff _ hC,map_ne_zero_iff _ hA]
    exact hτ
  have hGt : G t= -t:=by
    change G (algebraMap A R τ)= -algebraMap A R τ
    rw [IsScalarTower.algebraMap_apply A C R]
    change localSign g q.val hqfix (algebraMap C (Localization.AtPrime q.val) (algebraMap A C τ)) =_
    rw [localSign_map g q.val hqfix,commutes_apply hc,hsign,map_neg,map_neg]
  obtain ⟨π,hπ⟩:=IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨e,w,hew⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hπ
  have hGπ : Irreducible (G π):=hπ.map G
  obtain ⟨u,hu⟩:=IsDiscreteValuationRing.associated_of_irreducible R hπ hGπ
  have hu':G π=(u:R)*π:=hu.symm.trans (mul_comm _ _)
  have hn : q.val.ramificationIdx A=e := by
    apply Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow p q.val
    change Ideal.map (algebraMap A R) p=IsLocalRing.maximalIdeal R ^ e
    calc
      _ = Ideal.map (algebraMap A R) (Ideal.span {τ}) := congrArg (Ideal.map (algebraMap A R)) hspan
      _ = Ideal.span {t} := by rw [Ideal.map_span,Set.image_singleton]
      _ = IsLocalRing.maximalIdeal R ^ e := by
        rw [hew,Ideal.span_singleton_mul_left_unit w.isUnit,←Ideal.span_singleton_pow,
          ←(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
  have H := MultiplicationBudget.BReflection.odd_exp_and_residue_neg_one G hI hr hRchar
    hπ.ne_zero hu' hew hGt
  exact ⟨hn.symm ▸ H.1,π,u,hπ,hu',H.2⟩

theorem fixed_ramification_odd (α:A≃+*A) (g:C≃+*C) (hc:CommutesBase α g)
    (hg:Function.Involutive g) (p:Ideal A) [p.IsMaximal] (hp:BaseResidueFixed α p)
    (τ:A) (hτ:τ≠0) (hspan:p=Ideal.span {τ}) (hsign:α τ= -τ)
    (hchar:(-1:A⧸p)≠1)
    (q:p.primesOver C) (hfix:primeAction α g hc p hp q=q)
    (hgood:fixedResidueAuto α g hc p hp q hfix=1) :
    Odd (q.val.ramificationIdx A) :=
  (fixed_ramification_data α g hc hg p hp τ hτ hspan hsign hchar q hfix hgood).1

#print axioms fixed_ramification_data
#print axioms fixed_ramification_odd
end
end MultiplicationBudget.BReflection.Semilinear
