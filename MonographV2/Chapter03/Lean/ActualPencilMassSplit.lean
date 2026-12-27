import ActualCenterResidueDegree
import ActualCenterSign
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false

def actualMassSplit (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f))
    (hS:∀ i,polynomialSign P31 (f i)=f i) (n d:ℕ) : Prop :=
  let hf:=polySub_injective f hs
  letI := pencilBaseAlgebra f hf
  let α:=polynomialSign (L 31)
  let σ:=fractionSign P31
  let hc:CommutesBase α σ:=actual_base_commutes f hf hS
  let hσ := fractionSign_involutive P31
  let p:=zeroPrime (L 31)
  let hp := polynomialSign_baseResidueFixed (L 31)
  let C0:=integralClosure PencilBase PencilSource
  ∃ inst:Fintype (p.primesOver C0),
    letI := inst
    let g:=restrictInvolution α σ hc hσ
    let hg:=restrict_commutes α σ hc hσ
    let q₀:=actualCenterPrime f hs
    let good := fun q:p.primesOver C0 =>
      ∃ hfix:primeAction α g hg p hp q=q, fixedResidueAuto α g hg p hp q hfix=1
    letI : DecidablePred good := Classical.decPred _
    letI : DecidableEq (p.primesOver C0):=Classical.decEq _
    n%2 = (d + (∑ q ∈ (Finset.univ.filter good).erase q₀,
      q.val.ramificationIdx PencilBase*q.val.inertiaDeg PencilBase))%2

theorem actualMass_split (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f))
    (hS:∀ i,polynomialSign P31 (f i)=f i) (n:ℕ)
    (h: pencilMassParity f (polySub_injective f hs) hS n) :
    actualMassSplit f hs hS n (Module.finrank (K (specialFamily f)) (L 31)) := by
  classical
  let hf:=polySub_injective f hs
  letI := pencilBaseAlgebra f hf
  let α:=polynomialSign (L 31)
  let σ:=fractionSign P31
  let hc:CommutesBase α σ:=actual_base_commutes f hf hS
  let hσ:=fractionSign_involutive P31
  let p:=zeroPrime (L 31)
  let hp:=polynomialSign_baseResidueFixed (L 31)
  let C0:=integralClosure PencilBase PencilSource
  let g:=restrictInvolution α σ hc hσ
  let hg:=restrict_commutes α σ hc hσ
  let q₀:=actualCenterPrime f hs
  let good:=fun q:p.primesOver C0 =>
    ∃ hfix:primeAction α g hg p hp q=q, fixedResidueAuto α g hg p hp q hfix=1
  let w : p.primesOver C0→ℕ := fun q=>q.val.ramificationIdx PencilBase*q.val.inertiaDeg PencilBase
  obtain ⟨inst,H⟩:=h
  letI := inst
  letI : DecidablePred good := Classical.decPred _
  letI : DecidableEq (p.primesOver C0) := Classical.decEq _
  let S := Finset.univ.filter good
  have hm:q₀∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualCenter_good f hs hS⟩
  have hweight : w q₀=Module.finrank (K (specialFamily f)) (L 31) := by
    change (@Ideal.ramificationIdx C0 _ q₀.val PencilBase _ _) *
      (@Ideal.inertiaDeg C0 _ q₀.val PencilBase _ _)=_
    have h1 := actualCenter_ramification_one f hs
    have h2 := actualCenter_inertiaDeg f hs
    change @Ideal.ramificationIdx C0 _ q₀.val PencilBase _ _=1 at h1
    change @Ideal.inertiaDeg C0 _ q₀.val PencilBase _ _=_ at h2
    rw [h1,h2,one_mul]
  have Hsplit : n%2 = (Module.finrank (K (specialFamily f)) (L 31) + ∑ q ∈ S.erase q₀,w q)%2 := by
    change n%2=(∑ q ∈ S,w q)%2 at H
    rw [←hweight,add_comm,S.sum_erase_add w hm]
    exact H
  refine ⟨inst,?_⟩
  dsimp only
  simpa only [S,w,good,q₀,g,hg,hc,hσ,α,σ,p,hp,hf,C0] using Hsplit

theorem actualFirst_mass_split :
    actualMassSplit familyOne familyOne_special (family₁_sign_fixed _)
      OrderedB.N (Module.finrank (K actualG0Family) (L 31)) := by
  rw [←specialFamilyOne]
  exact actualMass_split _ _ _ _ full_first_pencil_mass

theorem actualSecond_mass_split :
    actualMassSplit familyTwo familyTwo_special (family₂_sign_fixed _)
      (Module.finrank (K actualG0Family) (L 31))
      (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31)) := by
  rw [←specialFamilyTwo]
  exact actualMass_split _ _ _ _ full_second_pencil_mass

#print axioms actualFirst_mass_split
#print axioms actualSecond_mass_split
end
end MultiplicationBudget.BReflection.Semilinear
