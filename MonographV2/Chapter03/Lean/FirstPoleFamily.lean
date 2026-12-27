import FirstPoleProfile
import FirstPoleDimension
import FirstPoleQScale

/-! Specialize the dimension bound and triangular test to the actual
original fiber. The three cubic constants are read from its quotient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2450000
set_option maxRecDepth 22000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]

def fromFiber (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) :
    Profile (ResidueField A) :=
  let Y := AffineB.F x.val
  let T := sectionT Y (origInput x.val)
  let q := view A (parameter K) (shiftR0 (Y/ₘT) (vOf Y T))
  let e := missingEntries A x
  ⟨fixedEntries A x,e 0,e 1,e 2,e 3,e 4,e 5,q 6,q 5,q 3⟩

theorem fiber_contradiction (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r)
    (t : (fromFiber A x).finalThree) : False := by
  obtain ⟨a,b,c,gen⟩ := t
  apply missing_rank hc x ht h4 pole a b c
  let z := extendByThree (fixedEntries A x) a b c
  let D := IntermediateField.adjoin ℚ (Set.range z)
  have g (i : Fin 30) : z i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have f : (fromFiber A x).covered D := by
    intro i
    have r := g i.succ.succ.succ
    simp only [z,extendByThree,Fin.cons_succ] at r
    exact r
  have all := gen D f (g 0) (g 1) (g 2)
  intro i
  fin_cases i
  · exact all 0
  · exact all 1
  · exact all 2
  · exact all 3
  · exact all 4
  · exact all 5

theorem fiber_triangle (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r) :
    (fromFiber A x).triangle := by
  intro D f chi p7 e
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let τ := parameter K
  have a : ∀ j, j≤6 → view A τ V j∈D := by
    intro j hj
    interval_cases j
    · exact f 0
    · exact f 1
    · exact f 2
    · exact chi
    · exact f 3
    · exact f 4
    · exact f 5
  have b : ∀ j, j=0 ∨ j=2 → view A τ W j∈D := by
    intro j hj
    rcases hj with rfl|rfl
    · exact f 6
    · exact f 7
  have c : ∀ j, j=1 ∨ j=2 → view A τ L j∈D := by
    intro j hj
    rcases hj with rfl|rfl
    · exact f 8
    · exact f 9
  have p : ∀ j, j=6 ∨ j=7 ∨ j=8 ∨ j=11 → view A τ P j∈D := by
    intro j hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact f 13
    · exact p7
    · exact f 14
    · exact e
  obtain ⟨_,p5,_,z5,_⟩ := cut_elimination hc x ht h4 pole a b c (f 10) p
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have h9 : (pOf Y T).coeff 9 = (vOf Y T).coeff 6 * (pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  have sc := scaled_divisions hc x ht
  rw [oddScale_eq hc x ht h4 pole] at sc
  obtain ⟨_,_,v0,p0,_,_,_⟩ := sc
  have tv : tracked A τ D V := tracked_centered (n:=6) (v_top hy ok.cent) (by decide) v0 a
  have q := const_read (parameter_ne K) hc.small hy ok.cent ok.P10 h9 tv p0 (f 14) e
  exact ⟨(q 6 (by decide)).mpr (f 13),(q 5 (by decide)).mpr p5,(q 3 (by decide)).trans z5.symm⟩

#print axioms fiber_contradiction
#print axioms fiber_triangle
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
