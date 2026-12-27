import FirstPoleWideOriginal

/-! Separate the only unbounded factors in the constant and linear columns. The odd shift remains an independent variable. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

def twist (V P : K[X]) (b : K) :=
  C (-(P.coeff 11))*X^3+C (-(P.coeff 8-V.coeff 5*P.coeff 11)-b*P.coeff 11)

def base (T V W L P O : K[X]) (z d b : K) :=
  let B := offset d b
  let A := W+B
  let J := twist V P b
  C (z^2)*O-C z*(A*P)-(W+2*B)*L+B*B*V-(C z*T+A)*J

def linear (T V W L P : K[X]) (z d b h : K) :=
  let B := offset d b
  let A := W+B
  let J := twist V P b
  let H := axis h
  2*H*B*V-C z*(H*P)-2*H*L+(C z*T+A)*(C (P.coeff 11)*X)-H*J

theorem split_aux (T V W L P O J B H N : K[X]) (x y : K[X]) (e : x*y=1) :
    x^2*(O-(y*W+y*B)*P-(y^2*W+2*y*(y*B))*(y*W+y*B+L)+
      y*B*(y*B)*V-(T+(y*W+y*B))*(y*J)) =
    x^2*O-x*((W+B)*P)-(W+2*B)*L+B*B*V-(x*T+(W+B))*J-y*((W+2*B)*(W+B)) ∧
    x*(2*H*(y*B)*V-H*P-(y^2*W+2*y*(y*B))*H-
      2*y*H*((y*W+y*B)+L)+(T+(y*W+y*B))*N-H*(y*J)) =
    2*H*B*V-x*(H*P)-2*H*L+(x*T+(W+B))*N-H*J-y*(H*(3*W+4*B)) := by
  have e2 : x^2*y^2=1 := by rw [←mul_pow,e,one_pow]
  constructor
  · linear_combination -x*((W+B)*P+T*J)*e+
      (-(W+2*B)*(y*(W+B)+L)+B*B*V-(W+B)*J)*e2
  linear_combination (2*H*B*V-2*H*L+(W+B)*N-H*J-y*(H*(3*W+4*B)))*e

theorem expansion (T V W L P O : K[X]) (z t d r h : K) (e : z*t=1) :
    let b := z*r
    let B := offset d b
    C (z^2)*constantPart T V W L P O t (t*d) r =
        base T V W L P O z d b-C t*((W+2*B)*(W+B)) ∧
    C z*linearPart T V W L P t (t*d) r h =
        linear T V W L P z d b h-C t*(axis h*(3*W+4*B)) := by
  intro b B
  have id : t*b=r := by unfold b;rw [←mul_assoc,mul_comm t,e,one_mul]
  have hh : offset (t*d) r=C t*B := by
    unfold B offset
    rw [←id,map_mul C t b,map_mul C t d,mul_add,mul_assoc]
  have j : C (-(t*P.coeff 11))*X^3+C (-(t*(P.coeff 8-V.coeff 5*P.coeff 11))-r*P.coeff 11)=
      C t*twist V P b := by
    unfold twist
    rw [←id]
    simp only [map_neg,map_mul,map_sub]
    ring
  have i : C z*C t=(1:K[X]) := by rw [←map_mul,e,map_one]
  simp only [constantPart,linearPart,base,linear,hh,j,map_pow,map_mul C 2 t,map_ofNat]
  exact split_aux T V W L P O (twist V P b) B (axis h) (C (P.coeff 11)*X) (C z) (C t) i

#print axioms expansion
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
