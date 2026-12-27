import FirstPeakWeights
import SixthBranchTrim
import FirstPeakOcticPairedWallFlip
import FirstPeakOcticPairedFlip
import FirstPeakOcticRankNormal
import FirstPeakOddPlace31
import FirstOddPrime

/-! The residual affine test is an integer polynomial system in ten coordinates, with the condition that the fifth odd coefficient is nonzero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Return
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual PencilTwist

open Paired
def finiteChart {R : Type} [CommRing R] (m : Bool) (z : Fin 10 → R) : Point R :=
  ⟨z 0,z 1,z 2,1,z 3,z 4,z 5,z 6,1,z 7,z 8,z 9,if m then 1 else 0,if m then 0 else 1,0,0⟩

def test {K : Type} [Field K] (m : Bool) (z : Fin 10 → K) :=
  Matrix (z 0) (z 1) (z 2) 1 (z 3) (z 4) (z 5) (z 6) 1 (z 7) (z 8) (z 9)
    (if m then 1 else 0) (if m then 0 else 1)

def rowRep {R : Type} [CommRing R] (p : Point R) : Fin 11 → R :=
  ![rep0 p,rep1 p,rep2 p,rep3 p,rep4 p,rep5 p,rep6 p,rep7 p,rep8 p,rep9 p,rep10 p]

variable {K : Type} [Field K] [CharZero K] {m : Bool} {z : Fin 10 → K}

theorem from_test (h : test m z) : Paired.Zero (finiteChart m z) := by
  unfold test at h
  constructor
  · simp only [h0,finiteChart]
    linear_combination h.row0
  · simp only [h1,finiteChart]
    linear_combination h.row1
  · simp only [h2,finiteChart]
    linear_combination h.row2
  · simp only [h3,finiteChart]
    linear_combination h.row3
  · simp only [h4,finiteChart]
    linear_combination h.row4
  · simp only [h5,finiteChart]
    linear_combination h.row5
  · simp only [h6,finiteChart]
    linear_combination h.row6
  · simp only [h7,finiteChart]
    linear_combination h.row7
  · simp only [h8,finiteChart]
    linear_combination h.row8
  · simp only [h9,finiteChart]
    linear_combination h.row9
  · simp only [h10,finiteChart]
    linear_combination h.row10

theorem to_test (h : Paired.Zero (finiteChart m z)) : test m z :=
  Paired.direct h rfl

theorem test_iff (m : Bool) (z : Fin 10 → K) :
    (∀ i, MvPolynomial.aeval z (rowRep (finiteChart m (MvPolynomial.X (R:=ℚ))) i)=0) ↔
      test m z := by
  let p := finiteChart m (MvPolynomial.X (R:=ℚ))
  let φ := (MvPolynomial.aeval z (R:=ℚ)).toRingHom
  have a : Paired.move φ p=finiteChart m z := by
    have e (i : Fin 10) : φ (MvPolynomial.X i)=z i := MvPolynomial.aeval_X _ _
    cases m <;> simp [Paired.move,p,finiteChart,e]
  have b (i : Fin 11) : φ (rowRep p i)=54*raw (finiteChart m z) i := by
    rw [←a]
    fin_cases i
    · exact link0 φ p
    · exact link1 φ p
    · exact link2 φ p
    · exact link3 φ p
    · exact link4 φ p
    · exact link5 φ p
    · exact link6 φ p
    · exact link7 φ p
    · exact link8 φ p
    · exact link9 φ p
    · exact link10 φ p
  constructor
  · intro t
    have zero (i : Fin 11) : raw (finiteChart m z) i=0 :=
      (mul_eq_zero.mp ((b i).symm.trans (t i))).resolve_left (by norm_num)
    exact to_test ⟨zero 0,zero 1,zero 2,zero 3,zero 4,zero 5,zero 6,zero 7,zero 8,zero 9,zero 10⟩
  intro h i
  have g := from_test h
  have r : raw (finiteChart m z) i=0 := by
    fin_cases i
    · exact g.e0
    · exact g.e1
    · exact g.e2
    · exact g.e3
    · exact g.e4
    · exact g.e5
    · exact g.e6
    · exact g.e7
    · exact g.e8
    · exact g.e9
    · exact g.e10
  exact (b i).trans (by rw [r,mul_zero])

#print axioms from_test
#print axioms to_test
#print axioms test_iff
end Return
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Specialization of either nonzero chart to an odd number field. The same ten coordinates then give an auxiliary place with odd ramification and odd residue degree over any chosen rational prime. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Return
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual PencilTwist

variable {K : Type} [Field K] [CharZero K]

def RankProblem (K : Type) [Field K] (m : Bool) : Prop :=
  ∃ z : Fin 10 → K, test m z ∧ z 7≠0

omit [CharZero K] in
theorem charts {x t c : K} (h : Affine x t c) : ∃ m, RankProblem K m := by
  obtain ⟨u,a,f,s,g,r,n,ng,j⟩ := h
  let z : Fin 10 → K := ![x,t,c,u,a,f,s,g,r,n]
  rcases j with p|q
  · exact ⟨true,z,p,ng⟩
  exact ⟨false,z,q,ng⟩

inductive RationalChart (m : Bool) : Prop where
  | intro (L : Type) [Field L] [CharZero L] [FiniteDimensional ℚ L]
      (d : Odd (Module.finrank ℚ L)) (y : RankProblem L m) : RationalChart m

theorem specialize_chart (q : FirstPlaces) (hf : Odd (firstInertia q)) (m : Bool)
    (h : RankProblem (peakK q) m) : RationalChart m := by
  obtain ⟨z,t,k⟩ := h
  let f := rowRep (finiteChart m (MvPolynomial.X (R:=ℚ)))
  have e : ∀ i, MvPolynomial.aeval z (f i)=0 := (test_iff m z).mpr t
  let c : Unit → MvPolynomial (Fin 10) ℚ := fun _ => MvPolynomial.X 7
  have w : ∀ i, MvPolynomial.aeval z (c i)≠0 := by
    intro i
    simpa only [c,MvPolynomial.aeval_X] using k
  obtain ⟨hy,ho⟩ := odd_labels q hf
  obtain ⟨p,hp,hd,x,hx,hg⟩ := specialize_independent_labels (peakY q) hy ho f c z e w
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  let _ : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap
    (algebraMap ℚ (AdjoinRoot p)).injective
  exact .intro (AdjoinRoot p) hd ⟨x,(test_iff m x).mp hx,by
    simpa only [c,MvPolynomial.aeval_X] using hg ()⟩

theorem RationalChart.localize {m : Bool} (h : RationalChart m) (p : ℕ) [Fact p.Prime]
    (contra : ∀ (L : Type) [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L],
      Odd (Module.finrank ℚ L) → RankProblem L m →
      ∀ (T : Type) [CommRing T] [IsDomain T] [CharZero T]
        [IsDiscreteValuationRing T] [Algebra T L] [IsFractionRing T L]
        [Algebra (ZMod p) (ResidueField T)] [CharP (ResidueField T) p]
        [FiniteDimensional (ZMod p) (ResidueField T)],
      (∃ π : T, Irreducible π ∧ ∃ n : ℕ, Odd n ∧ ∃ u : Tˣ, (p:T)=↑u * π^n) →
      Odd (Module.finrank (ZMod p) (ResidueField T)) → False) : False := by
  cases h with
  | intro L d y => exact odd_rational_place (E:=L) p d (contra L d y)

#print axioms charts
#print axioms specialize_chart
#print axioms RationalChart.localize
end Return
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
