import FirstPoleFreeFirstRead
import FirstPoleFreeLower
import FirstPoleFreeMultiply
import FirstPoleHorizontalBasics

/-! Exact formulas for the first mixed quotient and the two remainders in its even companion. Every factor multiplying a small coordinate is explicit. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

def slopeB (k c b l : K) := -b*k^2-c*l+3*k^2*l
def slopeK (k i l j p n : K) := k^2+i*l+(j+p)*k-n
def mainD (V W : K[X]) := V.coeff 2-V.coeff 4*W.coeff 2+W.coeff 2^3

theorem first_mixed {ω : K} (nw : ω≠0) (V W L P : K[X]) (h : L.coeff 5=ω) :
    let M := firstRest V W L P
    let k := W.coeff 2
    let j := adjustedJ W L/ω
    let p := P.coeff 11/ω
    let l := W.coeff 1
    let f := L.coeff 6
    let i := L.coeff 4
    let t := V.coeff 1/ω
    (-(mixedRow W M/ω))=mainD V W-lambdaCol V W/ω*(L.coeff 2-k*i)+
      f*(t+slopeB k (V.coeff 4) (V.coeff 5/ω) (l/ω))-l^2+
      kCol V W*slopeK k i (l/ω) j p (L.coeff 1/ω)+
      adjustedH V W/ω*(i-2*f*k)+(j+p)*k^2 := by
  intro M k j p l f i t
  obtain ⟨a,b,c⟩ := first_slots V W L P
  unfold M mixedRow
  rw [a,b,c]
  unfold mainD k j p l f i t slopeB slopeK kCol lambdaCol adjustedJ adjustedH
  rw [h]
  field_simp [nw]
  ring

theorem second_even [CharZero K] {ω : K} (nw : ω≠0) {V W : K[X]} (L : K[X])
    (v : Centered V 8) (w : Centered W 4) :
    let N := wbar V W*secondBase V W L-Polynomial.C (secondHead V W)*V
    let b := V.coeff 5
    let l := W.coeff 1
    (-(N.coeff 6-L.coeff 6*(N.coeff 5/ω)))-mainD V W-L.coeff 6*(N.coeff 5/ω-1)+
      kCol V W*(W.coeff 0-W.coeff 2^2)-15*ω^2*(lambdaCol V W/ω)^2/64=
      ((3*b+2*l)/ω)*(ω*(-5*b+2*l))/64 := by
  intro N b l
  have m : N.coeff 6=nSix V W L := (second_slots v w L).1
  rw [m]
  dsimp only [nSix,mainD,kCol,lambdaCol,l,b]
  field_simp [nw]
  ring

theorem adjusted_three (V W : K[X]) (ω : K) :
    a3 V W/ω=V.coeff 1/ω-V.coeff 6*(V.coeff 3/ω)-
      W.coeff 2*(V.coeff 3/ω-V.coeff 6*(V.coeff 5/ω))-
      W.coeff 1/ω*(V.coeff 4-V.coeff 6^2) := by
  unfold a3 a5 a6
  ring

#print axioms first_mixed
#print axioms second_even
#print axioms adjusted_three
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
