import FourRawFlat
open Polynomial SignBudget
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 2000000

def monoLowerOutput (x : LowerRows) : Poly :=
  let r := x.1
  let g1 := firstRegister r
  let g2 := secondLeft r*secondRight r
  let l := x.2.1
  let h := x.2.2.1
  let g3 := (g2+C (l 2)*g1+C (l 1)*X+C (l 0))*
    (g2+C (h 2)*g1+C (h 1)*X+C (h 0))
  let L := x.2.2.2.1
  let R := x.2.2.2.2.1
  let lower (q : Free4) := C (q 0)+C (q 1)*X+C (q 2)*g1+C (q 3)*g2
  let g4 := (g3+lower L)*(g3+lower R)
  g4+C (x.2.2.2.2.2.1)*g3+lower x.2.2.2.2.2.2

def normalizedShape (x : CenteredRows) : Shape9 :=
  let p := x.2.1
  let d := x.2.2.2.1
  ![p 0,p 1,p 2,p 3,d 3,d 2,d 1,d 0,x.2.2.2.2.1]

theorem centered_row_output (x : LowerRows) :
    let y := centeredForward x
    monoLowerOutput x = normalizedOutput (y.1 0) (normalizedShape y) y.2.2.1 y.2.2.2.2.2 := by
  rcases x with ⟨r,l,h,L,R,cc,w⟩
  let c := firstTwoCenter r
  let p := (thirdForward (c,l,h)).2
  have hf := firstTwo_centered_operand r
  have hg1 : firstRegister r=g1Centered c := hf.1
  have hg2 : secondLeft r*secondRight r=g2Centered c := by
    unfold g2Centered
    rw [hf.2.1,hf.2.2]
  have htL := third_row_identity c l
  have htR := third_row_identity c h
  have hthirdL : thirdPairL p=thirdRowCenter c l :=
    (thirdPair_left (thirdRowCenter c l) (thirdRowCenter c h)).1
  have hthirdR : thirdPairR p=thirdRowCenter c h :=
    (thirdPair_left (thirdRowCenter c l) (thirdRowCenter c h)).2
  rw [←hthirdL] at htL
  rw [←hthirdR] at htR
  have hg3 :
      (g2Centered c+C (l 2)*g1Centered c+C (l 1)*X+C (l 0))*
      (g2Centered c+C (h 2)*g1Centered c+C (h 1)*X+C (h 0))=actualG3 c p := by
    rw [htL,htR]
    simp [actualG3,thirdPairL,thirdPairR]
  let LL := fourthRowCenter c p L
  let RR := fourthRowCenter c p R
  let u := fourthU LL RR
  let dd := fourthD p LL RR
  let P := readoutCenter c p cc w
  change monoLowerOutput (r,l,h,L,R,cc,w) =
    normalizedOutput (c 0) (![p 0,p 1,p 2,p 3,dd 3,dd 2,dd 1,dd 0,cc]) u P
  unfold monoLowerOutput
  dsimp only [Prod.fst,Prod.snd]
  rw [hg1,hg2,hg3, fourth_row_identity c p L, fourth_row_identity c p R,
    lower4_identity c w,g3_residual]
  have h4 := fourthPair_left p LL RR
  change (Ncore c p + freePoly (X+C (c 0)) LL)*(Ncore c p + freePoly (X+C (c 0)) RR) +
    C cc*(Ncore c p+freePoly (X+C (c 0)) (residual3 p))+freePoly (X+C (c 0)) (lower4Center c w)
      = normalizedOutput (c 0) (![p 0,p 1,p 2,p 3,dd 3,dd 2,dd 1,dd 0,cc]) u P
  have hL : u+fourthDInverse p dd=LL := h4.1
  have hR : u-fourthDInverse p dd=RR := h4.2
  rw [←hL,←hR]
  -- The final actual expansion is a small polynomial identity in the centered basis.
  apply Polynomial.funext
  intro x
  simp [normalizedOutput,Ncore,freePoly,readoutCenter,P,fourthDInverse]
  ring

#print axioms centered_row_output
end
end MF01.FourBoundary
