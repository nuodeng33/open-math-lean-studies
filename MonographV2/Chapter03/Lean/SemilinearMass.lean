import SemilinearResidue
open scoped BigOperators
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {A K L:Type} [CommRing A] [Field K] [Field L]
  [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- Restriction of a true sign-changing semilinear involution to the
integral closure. Integrality is transported by mapping its monic equation
through the actual base automorphism. -/
def restrictInvolution (α:A≃+*A) (σ:L≃+*L) (hc:CommutesBase α σ)
    (hσ:Function.Involutive σ) :
    integralClosure A L ≃+* integralClosure A L where
  toFun x:=⟨σ x.val,IsIntegral.map_of_comp_eq α.toRingHom σ.toRingHom hc.symm x.property⟩
  invFun x:=⟨σ x.val,IsIntegral.map_of_comp_eq α.toRingHom σ.toRingHom hc.symm x.property⟩
  left_inv x:=Subtype.ext (hσ x.val)
  right_inv x:=Subtype.ext (hσ x.val)
  map_mul' x y:=Subtype.ext (map_mul σ x.val y.val)
  map_add' x y:=Subtype.ext (map_add σ x.val y.val)

lemma restrict_involutive (α:A≃+*A) (σ:L≃+*L) (hc:CommutesBase α σ)
    (hσ:Function.Involutive σ) :
    Function.Involutive (restrictInvolution α σ hc hσ) :=
  fun x=>Subtype.ext (hσ x.val)

lemma restrict_commutes (α:A≃+*A) (σ:L≃+*L) (hc:CommutesBase α σ)
    (hσ:Function.Involutive σ) : CommutesBase α (restrictInvolution α σ hc hσ) := by
  ext a
  exact commutes_apply hc a

variable [IsDomain A] [IsPrincipalIdealRing A] [IsFractionRing A K]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- Genuine semilinear total mass on every prime of the normalization,
retaining exactly fixed primes with trivial residue action. The actual
base uniformizer is allowed, in particular, to change sign. -/
theorem semilinear_mass_parity
    (α:A≃+*A) (σ:L≃+*L) (hc:CommutesBase α σ) (hσ:Function.Involutive σ)
    (p:Ideal A) [p.IsMaximal] (hp:BaseResidueFixed α p) (hn:p≠⊥) :
    ∃ inst : Fintype (p.primesOver (integralClosure A L)),
      letI := inst
      let g:=restrictInvolution α σ hc hσ
      let hg:=restrict_commutes α σ hc hσ
      let good := fun q:p.primesOver (integralClosure A L) =>
        ∃ hfix:primeAction α g hg p hp q=q, fixedResidueAuto α g hg p hp q hfix=1
      letI : DecidablePred good := Classical.decPred _
      Module.finrank K L % 2 =
        (∑ q ∈ Finset.univ.filter good,q.val.ramificationIdx A*q.val.inertiaDeg A) % 2 := by
  classical
  obtain ⟨inst,hmass⟩:=MultiplicationBudget.BReflection.normalization_mass A K L p
  let _:=inst
  let C:=integralClosure A L
  let _ : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  let _ : Module.Finite A C := IsIntegralClosure.finite A K L C
  let _ : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A K L C
  let g:=restrictInvolution α σ hc hσ
  let hg:=restrict_commutes α σ hc hσ
  let w : p.primesOver C→ℕ := fun q=>q.val.ramificationIdx A*q.val.inertiaDeg A
  let good : p.primesOver C→Prop := fun q=>
    ∃ hfix:primeAction α g hg p hp q=q, fixedResidueAuto α g hg p hp q hfix=1
  let _ : DecidablePred good := Classical.decPred _
  have hI : Function.Involutive (primeAction α g hg p hp) :=
    primeAction_involutive α g hg p hp (restrict_involutive α σ hc hσ)
  have hnC : p.map (algebraMap A C) ≠ ⊥ := by
    have hi : Function.Injective (algebraMap A C) := FaithfulSMul.algebraMap_injective A C
    exact (Ideal.map_eq_bot_iff_of_injective hi).mp.mt hn
  have hw (q:p.primesOver C) : w (primeAction α g hg p hp q)=w q := by
    unfold w
    rw [ramification_preserved α g hg p hp hnC,inertia_preserved α g hg p hp]
  have hsplit : ∑ q:p.primesOver C,w q =
      (∑ q ∈ Finset.univ.filter good,w q)+(∑ q ∈ Finset.univ.filter (fun q=>¬good q),w q) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ good w).symm
  have heven : Even (∑ q ∈ Finset.univ.filter (fun q=>¬good q),w q) := by
    apply MultiplicationBudget.BReflection.even_weight_sum _ (primeAction α g hg p hp) w hI
    · intro q hq
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hq ⊢
      intro hbad
      have hqfix : primeAction α g hg p hp q=q := by
        obtain ⟨hfix,_⟩:=hbad
        exact hfix.symm.trans (hI q)
      rw [hqfix] at hbad
      exact hq hbad
    · exact hw
    · intro q hq hfix
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hq
      exact fixed_nontrivial_even α g hg p hp (restrict_involutive α σ hc hσ) q hfix
        (fun he=>hq ⟨hfix,he⟩)
  refine ⟨inst,?_⟩
  dsimp only
  change Module.finrank K L % 2 = (∑ q ∈ Finset.univ.filter good,w q) % 2
  rw [←hmass]
  change (∑ q:p.primesOver C,w q)%2=_
  rw [hsplit,Nat.add_mod,Nat.even_iff.mp heven,add_zero,Nat.mod_mod]

#print axioms semilinear_mass_parity
end
end MultiplicationBudget.BReflection.Semilinear
