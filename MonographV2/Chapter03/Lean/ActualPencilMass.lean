import ActualPencilDegree
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false

def pencilMassParity (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f))
      (hs:∀ i,polynomialSign P31 (f i)=f i) (n:ℕ) : Prop :=
  letI := pencilBaseAlgebra f hf
  let α := polynomialSign (L 31)
  let σ := fractionSign P31
  let hc:CommutesBase α σ := actual_base_commutes f hf hs
  let hσ := fractionSign_involutive P31
  let p := zeroPrime (L 31)
  let hp := polynomialSign_baseResidueFixed (L 31)
  let C := integralClosure PencilBase PencilSource
  ∃ inst : Fintype (p.primesOver C),
    letI := inst
    let g := restrictInvolution α σ hc hσ
    let hg := restrict_commutes α σ hc hσ
    let good := fun q:p.primesOver C =>
      ∃ hfix:primeAction α g hg p hp q=q, fixedResidueAuto α g hg p hp q hfix=1
    letI : DecidablePred good := Classical.decPred _
    n % 2 = (∑ q ∈ Finset.univ.filter good,q.val.ramificationIdx PencilBase*q.val.inertiaDeg PencilBase)%2

theorem actualPencil_mass (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f))
    (hs:∀ i,polynomialSign P31 (f i)=f i) (n:ℕ)
    (hn:letI := pencilAlgebra f hf; Module.finrank PencilField PencilSource=n) :
    pencilMassParity f hf hs n := by
  letI := pencilAlgebra f hf
  letI := pencilBaseAlgebra f hf
  letI := pencilTower f hf
  letI := actualPencilFinite f hf
  have : CharZero PencilField := inferInstance
  letI : Algebra.IsSeparable PencilField PencilSource := inferInstance
  have h := semilinear_mass_parity (K:=PencilField) (L:=PencilSource)
    (polynomialSign (L 31)) (fractionSign P31) (actual_base_commutes f hf hs)
    (fractionSign_involutive P31) (zeroPrime (L 31))
    (polynomialSign_baseResidueFixed (L 31)) (zeroPrime_ne_bot (L 31))
  rw [hn] at h
  exact h

theorem full_first_pencil_mass :
    pencilMassParity familyOne familyOne_injective (family₁_sign_fixed _) OrderedB.N :=
  actualPencil_mass _ _ _ _ actualFirstDegree

theorem full_second_pencil_mass :
    pencilMassParity familyTwo familyTwo_injective (family₂_sign_fixed _)
      (Module.finrank (K actualG0Family) (L 31)) :=
  actualPencil_mass _ _ _ _ actualSecondDegree

#print axioms full_first_pencil_mass
#print axioms full_second_pencil_mass
end
end MultiplicationBudget.BReflection.Semilinear
