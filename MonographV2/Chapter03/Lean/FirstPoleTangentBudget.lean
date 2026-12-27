import FirstPoleWrittenElim
import FirstPoleSlotsOfFactor

/-! A six-dimensional monic factor with its three lower entries
unknown, and a polynomial of degree at most five. For every possible
degree of the gcd the two polynomials together use at most four
additional entries. The degree-four case includes multiple roots. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E] {D : IntermediateField ℚ E}

namespace Tangent

theorem budget {T H P Y : E[X]} {ρ : E} {S : Set E}
    (t : T.Monic) (nt : T.natDegree=6)
    (h : H≠0) (nh : H.natDegree≤4) (np : P.natDegree≤5)
    (relation : T ∣ H*P+(Y+C ρ))
    (top : ∀ i, 3 ≤ i → T.coeff i∈algSpan S)
    (dir : written (algSpan S) H)
    (known : written (algSpan S) Y) :
    ∃ z : Fin 4 → E, written (algSpan (S ∪ Set.range z)) T ∧
      written (algSpan (S ∪ Set.range z)) P := by
  obtain ⟨G,g,gt,gh,cop⟩ := factorization t h
  let q := G.natDegree
  have q4 : q≤4 := (natDegree_le_of_dvd gh h).trans nh
  let z : Fin 4 → E := fun j =>
    if j.val<q then P.coeff (5-j.val) else if j.val=3 then ρ else T.coeff j.val
  let L := algSpan (S ∪ Set.range z)
  have add (j : Fin 4) : z j∈L :=
    algSpan_superset _ (Or.inr ⟨j,rfl⟩)
  have incl : algSpan S ≤ L :=
    algSpan_mono (fun _ ha => algSpan_superset _ (Or.inl ha))
  have wh : written L H := fun i => incl (dir i)
  have wy : written L Y := fun i => incl (known i)
  have wg : written L G := wh.factor h g gh
  have wt : written L T := by
    refine written.fill_multiple g wg gt ?_
    intro i hi
    by_cases e : 3 ≤ i
    · exact incl (top i e)
    change q ≤ i at hi
    have v := add ⟨i,by omega⟩
    change (if i<q then P.coeff (5-i) else if i=3 then ρ else T.coeff i)∈L at v
    rwa [ite_eq_right (by omega : ¬ i<q),ite_eq_right (by omega : i≠3)] at v
  have extra (e : G.natDegree=0) : ρ∈L := by
    have v := add 3
    change (if 3<q then P.coeff (5-3) else if 3=3 then ρ else T.coeff 3)∈L at v
    change q=0 at e
    rwa [ite_eq_right (by omega : ¬ 3<q),ite_eq_left rfl] at v
  obtain ⟨m,f,s⟩ := recover_remainder t g gt gh cop wt wg wh wy relation extra
  refine ⟨z,wt,written.fill m f s ?_⟩
  intro i hi
  by_cases u : 5 < i
  · rw [coeff_eq_zero_above np u]
    exact L.zero_mem
  rw [natDegree_divByMonic _ g,nt] at hi
  change 6-q ≤ i at hi
  have v := add ⟨5-i,by omega⟩
  change (if 5-i<q then P.coeff (5-(5-i)) else
    if 5-i=3 then ρ else T.coeff (5-i))∈L at v
  rwa [ite_eq_left (by omega : 5-i<q),show 5-(5-i)=i by omega] at v

#print axioms budget
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
