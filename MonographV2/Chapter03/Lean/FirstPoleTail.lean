import FirstPoleBounded

/-! Separate the terms of degrees zero through three in the low
displacement. The last term is a polynomial of degree two in X. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {K : Type} [Field K]

def offset (d r : K) : K[X] := C r*X + C d
def axis (h : K) : K[X] := X^2 + C h

def constantPart (T V W L P O : K[X]) (t d r : K) :=
  let B := offset d r
  let A := C t*W+B
  let J := C (-(t*P.coeff 11))*X^3+C (-(t*(P.coeff 8-V.coeff 5*P.coeff 11))-r*P.coeff 11)
  O-A*P-(C (t^2)*W+C (2*t)*B)*(A+L)+B*B*V-(T+A)*J

def linearPart (T V W L P : K[X]) (t d r h : K) :=
  let B := offset d r
  let A := C t*W+B
  let H := axis h
  let J := C (-(t*P.coeff 11))*X^3+C (-(t*(P.coeff 8-V.coeff 5*P.coeff 11))-r*P.coeff 11)
  2*H*B*V-H*P-(C (t^2)*W+C (2*t)*B)*H-C (2*t)*H*(A+L)
    +(T+A)*(C (P.coeff 11)*X)-H*J

def squarePart (T V W P : K[X]) (t d r h : K) :=
  let H := axis h
  H*H*V-C (2*t)*H*H-(T+(C t*W+offset d r))+H*(C (P.coeff 11)*X)

theorem split_remainder (T V W L P O Z : K[X]) (t c s r h : K)
    (eq : let S := small c s r
          let E := C t*W+S
          let D := dFactor T W t c s r
          let e := P.coeff 11
          Z=O-E*P-(C (t^2)*W+C (2*t)*S)*(E+L)+S*S*V-
            D*(C (-(t*e))*X^3+C (-(s*e))*X+C (s^2-t*(P.coeff 8-V.coeff 5*e)-r*e))) :
    let d := c-h*s
    Z=constantPart T V W L P O t d r + C s * linearPart T V W L P t d r h +
      C (s^2)*squarePart T V W P t d r h - C (s^3)*axis h := by
  let d := c-h*s
  let B := offset d r
  let H := axis h
  have hs : small c s r = B+C s*H := by
    simp only [small,B,d,offset,H,axis,map_sub,map_mul]
    ring
  have hd : dFactor T W t c s r = T+(C t*W+small c s r) := by
    unfold dFactor small
    ring
  dsimp only at eq ⊢
  rw [eq,hd,hs]
  change _=constantPart T V W L P O t d r + C s*linearPart T V W L P t d r h +
    C (s^2)*squarePart T V W P t d r h-C (s^3)*H
  simp only [constantPart,linearPart,squarePart,B,H,map_sub,map_pow,map_mul,map_neg,map_ofNat]
  ring

theorem actual_split (z : AffineB.Labels K) [CharZero K] (h : K) :
    let Y := AffineB.F z
    let w := origInput z
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let d := w.c-h*w.s
    Y%ₘAffineB.twelfth z = constantPart T V W L P (Y%ₘT) w.t d w.r +
      C w.s * linearPart T V W L P w.t d w.r h +
      C (w.s^2)*squarePart T V W P w.t d w.r h-C (w.s^3)*axis h := by
  let Y := AffineB.F z
  let w := origInput z
  let T := sectionT Y w
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have h9 : (pOf Y T).coeff 9 = (vOf Y T).coeff 6 * (pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  have a := (SecondPole.three_low_slots hy ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r).2.2.2
  have b := split_remainder T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT)
    (Y%ₘsecD Y w) w.t w.c w.s w.r h a
  have orig : secD Y w = AffineB.twelfth z := (original_factors z).2
  rw [orig] at b
  exact b

#print axioms split_remainder
#print axioms actual_split
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
