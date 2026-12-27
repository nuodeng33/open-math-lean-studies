import ActualUnscaledFiniteShared
import ActualNormalizedMass
import ActualGoodPrime
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
theorem normalizedFinite_unscaled (c:Level) (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f))
    (q:PencilPrimes f hs) (h:normalizedFinite f hs q) : actualUnscaledFinite c f hs q := by
  letI : Algebra PencilBase PencilSource := pencilBaseAlgebra f (polySub_injective f hs)
  letI : q.val.IsPrime := q.property.1
  intro j
  obtain ⟨a,ha⟩:=h j
  refine ⟨a*(algebraMap PencilBase (Localization.AtPrime q.val) X)^(c j%2),?_⟩
  rw [map_mul,map_pow,primeToField_base,ha]
  change _*(baseEmbedding f (polySub_injective f hs) X)^(c j%2)=_
  rw [baseEmbedding_X]
  rfl

/-- Original first reduction: sum of actual good infinite centers, with the
unscaled physical 31 source coordinates (not chosen normalized coordinates). -/
def actualRawMass (c:Level) (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f))
    (hS:∀ i,polynomialSign P31 (f i)=f i) (n d:ℕ) : Prop :=
  let hf:=polySub_injective f hs
  letI := pencilBaseAlgebra f hf
  let p:=zeroPrime (L 31)
  let C0:=integralClosure PencilBase PencilSource
  ∃ inst:Fintype (p.primesOver C0),
    letI := inst
    let good := fun q:p.primesOver C0 => actualGood f hs hS q ∧ ¬actualUnscaledFinite c f hs q
    letI : DecidablePred good := Classical.decPred _
    n%2=(d + ∑ q ∈ Finset.univ.filter good,q.val.ramificationIdx PencilBase*q.val.inertiaDeg PencilBase)%2

theorem actualRawMass_of_normalized (c:Level) (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f))
    (hS:∀ i,polynomialSign P31 (f i)=f i) (n d:ℕ)
    (hEq:∀ q:PencilPrimes f hs,actualGood f hs hS q→
      (actualUnscaledFinite c f hs q↔normalizedFinite f hs q))
    (H:actualNormalizedMass f hs hS n d) : actualRawMass c f hs hS n d := by
  classical
  let hf:=polySub_injective f hs
  letI := pencilBaseAlgebra f hf
  let p:=zeroPrime (L 31)
  let C0:=integralClosure PencilBase PencilSource
  obtain ⟨inst,H⟩:=H
  letI := inst
  let G:=fun q:p.primesOver C0=>actualGood f hs hS q ∧ ¬normalizedFinite f hs q
  let I:=fun q:p.primesOver C0=>actualGood f hs hS q ∧ ¬actualUnscaledFinite c f hs q
  letI : DecidablePred G := Classical.decPred _
  letI : DecidablePred I := Classical.decPred _
  have hfilter : Finset.univ.filter G=Finset.univ.filter I := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,G,I]
    constructor
    · rintro ⟨hG,hN⟩
      exact ⟨hG,fun h=>hN ((hEq q hG).1 h)⟩
    · rintro ⟨hG,hR⟩
      exact ⟨hG,fun h=>hR ((hEq q hG).2 h)⟩
  change n%2=(d+∑ q ∈ Finset.univ.filter G,q.val.ramificationIdx PencilBase*q.val.inertiaDeg PencilBase)%2 at H
  rw [hfilter] at H
  exact ⟨inst,H⟩

end
end MultiplicationBudget.BReflection.Semilinear
