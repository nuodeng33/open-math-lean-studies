module
public import DropUnion.CActualSquare
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

lemma cVPlus_cap12 (p : PrefixParams) {u : ℝ[X]} (hu : u ∈ VPlus_sub p) : HasCap 12 u := by
  obtain ⟨uT,uH,uQ,uS,uX,rfl⟩ := (mem_VPlus_iff p u).mp hu
  exact hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_T p))
    (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
    (hasCap_mono (by decide) (hasCap_eplus _ _ _))

lemma cVplusP_cap24 (p : PrefixParams) {P v : ℝ[X]} (hP : HasCap 24 P)
    (hv : v ∈ V_sub p ⊔ Submodule.span ℝ ({P} : Set ℝ[X])) : HasCap 24 v := by
  obtain ⟨v₁,hv₁,v₂,hv₂,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv₂
  exact hasCap_add (hasCap_mono (by decide) (mem_V_sub_props p hv₁).1) (hasCap_smul a hP)

def cTerminal (p : PrefixParams) (P u w : ℝ[X]) := (P+u)*(H_drop p+w)

/-- Original terminal shifts are unique among *all* finite competitors at the same fifth
representative, even when the competitor itself has no regularity assumption. -/
theorem cTerminal_unique (p : PrefixParams) {P u u' w w' : ℝ[X]}
    (hPcap : HasCap 24 P) (hP24 : P.coeff 24 = 1) (hP23 : P.coeff 23 = 0)
    (hu : u ∈ VPlus_sub p) (hu' : u' ∈ VPlus_sub p)
    (hw : w ∈ EPlus_sub) (hw' : w' ∈ EPlus_sub) (hKw : K_drop p w ≠ 0)
    (he : cTerminal p P u w - cTerminal p P u' w' ∈
      V_sub p ⊔ Submodule.span ℝ ({P} : Set ℝ[X])) : u'=u ∧ w'=w := by
  obtain ⟨wQ,wS,wX,rfl⟩ := (mem_EPlus_iff w).mp hw
  obtain ⟨wQ',wS',wX',rfl⟩ := (mem_EPlus_iff w').mp hw'
  let a := eplusPoly wQ wS wX
  let b := eplusPoly wQ' wS' wX'
  have hR : cTerminal p P u a - cTerminal p P u' b =
      (P*a+u*(H_drop p+a))-(P*b+u'*(H_drop p+b)) := by unfold cTerminal; ring
  have hcap := cVplusP_cap24 p hPcap he
  rw [hR] at hcap
  obtain ⟨h28,h26,h25⟩ :=
    cEdge_shift_w_recovery p hPcap hP24 hP23 (cVPlus_cap12 p hu) wQ wS wX
  obtain ⟨h28',h26',h25'⟩ :=
    cEdge_shift_w_recovery p hPcap hP24 hP23 (cVPlus_cap12 p hu') wQ' wS' wX'
  have hQ := hcap 28 (by decide)
  have hS := hcap 26 (by decide)
  have hX := hcap 25 (by decide)
  change ((P*a+u*(H_drop p+a))-(P*b+u'*(H_drop p+b))).coeff 28=0 at hQ
  change ((P*a+u*(H_drop p+a))-(P*b+u'*(H_drop p+b))).coeff 26=0 at hS
  change ((P*a+u*(H_drop p+a))-(P*b+u'*(H_drop p+b))).coeff 25=0 at hX
  change ((P*eplusPoly wQ wS wX+u*(H_drop p+eplusPoly wQ wS wX))-(P*eplusPoly wQ' wS' wX'+u'*(H_drop p+eplusPoly wQ' wS' wX'))).coeff 28=0 at hQ
  change ((P*eplusPoly wQ wS wX+u*(H_drop p+eplusPoly wQ wS wX))-(P*eplusPoly wQ' wS' wX'+u'*(H_drop p+eplusPoly wQ' wS' wX'))).coeff 26=0 at hS
  change ((P*eplusPoly wQ wS wX+u*(H_drop p+eplusPoly wQ wS wX))-(P*eplusPoly wQ' wS' wX'+u'*(H_drop p+eplusPoly wQ' wS' wX'))).coeff 25=0 at hX
  rw [Polynomial.coeff_sub,h28,h28'] at hQ
  rw [Polynomial.coeff_sub,h26,h26'] at hS
  rw [Polynomial.coeff_sub,h25,h25'] at hX
  have hQe : wQ'=wQ := by linarith
  have hSe : wS'=wS := by rw [hQe] at hS; linarith
  have hXe : wX'=wX := by rw [hQe] at hX; linarith
  subst wQ'; subst wS'; subst wX'
  have hprod : (u-u')*(H_drop p+eplusPoly wQ wS wX) ∈
      V_sub p ⊔ Submodule.span ℝ ({P} : Set ℝ[X]) := by
    convert he using 1
    unfold cTerminal
    ring
  have huu := cEdge_shift_u_injective p hP24 hw hKw (Submodule.sub_mem _ hu hu') hprod
  exact ⟨(sub_eq_zero.mp huu).symm,rfl⟩
#print axioms cTerminal_unique
end
end MultiplicationBudget.DropUnion
