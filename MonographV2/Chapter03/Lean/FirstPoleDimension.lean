import FirstPoleLabels

/-! Twenty-seven entries are common to every subcase of the low shift.
If three further scalars recover the remaining six coordinates, then
the 31 independent pencil labels would lie in a field of rank at most 30. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]

def fixedEntries (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) :
    Fin 27 → ResidueField A :=
  let Y := AffineB.F x.val
  let w := origInput x.val
  let T := sectionT Y w
  let b := view A (parameter K)
  let V := b (vOf Y T)
  let W := b (wOf Y T)
  let L := b (lOf Y T)
  let P := b (pOf Y T)
  let O := b (Y%ₘT)
  ![V 0,V 1,V 2,V 4,V 5,V 6,W 0,W 2,L 1,L 2,red A w.t,P 0,P 2,P 6,P 8,
    O 0,O 1,O 2,O 3,O 4,O 5,O 6,O 7,O 8,O 9,O 10,O 11]

def missingEntries (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) :
    Fin 6 → ResidueField A :=
  let Y := AffineB.F x.val
  let w := origInput x.val
  let T := sectionT Y w
  let b := view A (parameter K)
  let P := b (pOf Y T)
  let z := scaledSlot A (parameter K) w.s (lOf Y T) (pOf Y T)
  ![b (vOf Y T) 3,P 7,P 11,z 6,z 5,z 3]

def extendByThree {E : Type} (f : Fin 27 → E) (a b c : E) : Fin 30 → E :=
  Fin.cons a (Fin.cons b (Fin.cons c f))

theorem missing_rank (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r)
    (a b c : ResidueField A)
    (gen : ∀ i, missingEntries A x i ∈ IntermediateField.adjoin ℚ
      (Set.range (extendByThree (fixedEntries A x) a b c))) : False := by
  let z := extendByThree (fixedEntries A x) a b c
  let D := IntermediateField.adjoin ℚ (Set.range z)
  have primary (i : Fin 27) : fixedEntries A x i ∈ D := by
    apply IntermediateField.subset_adjoin ℚ _
    exact ⟨i.succ.succ.succ,by simp only [z,extendByThree,Fin.cons_succ]⟩
  apply too_few hc x z (by decide)
  apply recover_labels hc x ht h4 pole (D:=D)
  · intro j hj
    interval_cases j
    · exact primary 0
    · exact primary 1
    · exact primary 2
    · exact gen 0
    · exact primary 3
    · exact primary 4
    · exact primary 5
  · intro j hj
    rcases hj with rfl|rfl
    · exact primary 6
    · exact primary 7
  · intro j hj
    rcases hj with rfl|rfl
    · exact primary 8
    · exact primary 9
  · exact primary 10
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact primary 13
    · exact gen 1
    · exact primary 14
    · exact gen 2
  · intro j hj
    rcases hj with rfl|rfl
    · exact primary 11
    · exact primary 12
  · intro j hj
    interval_cases j
    · exact primary 15
    · exact primary 16
    · exact primary 17
    · exact primary 18
    · exact primary 19
    · exact primary 20
    · exact primary 21
    · exact primary 22
    · exact primary 23
    · exact primary 24
    · exact primary 25
    · exact primary 26
  exact ⟨gen 3,gen 4,gen 5⟩

#print axioms missing_rank
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
