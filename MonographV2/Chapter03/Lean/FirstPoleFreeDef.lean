import FirstPoleWideBasis
import FirstPoleWideMixedB

/-! The original three reciprocal rows with the linear combination of degrees three, five and six. The displacements in the fifth and the mixed third slot keep their original scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear

def kCol (V W : K[X]) := V.coeff 6-2*W.coeff 2
def lambdaCol (V W : K[X]) := V.coeff 5-2*W.coeff 1
def mixedRow (W R : K[X]) :=
  R.coeff 3-W.coeff 2*R.coeff 5-W.coeff 1*R.coeff 6

structure Projected (V W L P D M N : K[X]) (ω s r X₀ u : K) : Prop where
  six : 0=D.coeff 6+X₀*(M.coeff 6-s)+X₀^2*N.coeff 6+X₀^3*kCol V W+L.coeff 6*u
  five : 0=D.coeff 5/ω+X₀*(M.coeff 5/ω-r/ω)+X₀^2*(N.coeff 5/ω)+
    X₀^3*(lambdaCol V W/ω)+L.coeff 5/ω*u
  three : 0=mixedRow W D/ω+X₀*(mixedRow W M/ω-kCol V W*(r/ω)-lambdaCol V W/ω*s)+
    X₀^2*(mixedRow W N/ω)+X₀^3*(2*kCol V W*(lambdaCol V W/ω)-adjustedH V W/ω)+
    (adjustedJ W L/ω-P.coeff 11/ω)*u

theorem from_original [CharZero K] (x : AffineB.Labels K) (ω : K) :
    let w := origInput x
    let Y := AffineB.F x
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let Q := Y/ₘT
    Projected V W (lOf Y T) (pOf Y T) (shiftR0 Q V) (shiftR1 Q V U) (shiftR2 Q V U)
      ω w.s w.r w.x w.u := by
  intro w Y T V W U Q
  let L := lOf Y T
  let P := pOf Y T
  let R := shiftR3 Q V U
  let D := shiftR0 Q V
  let M := shiftR1 Q V U
  let N := shiftR2 Q V U
  have a : 0=D.coeff 6+w.x*M.coeff 6+w.x^2*N.coeff 6+w.x^3*R.coeff 6+
      (L.coeff 6-(if (6:ℕ)=3 then P.coeff 11 else 0))*w.u-w.x*shiftLin w.s w.r U 6 :=
    cubic_raw x 6 (by decide)
  have b : 0=D.coeff 5+w.x*M.coeff 5+w.x^2*N.coeff 5+w.x^3*R.coeff 5+
      (L.coeff 5-(if (5:ℕ)=3 then P.coeff 11 else 0))*w.u-w.x*shiftLin w.s w.r U 5 :=
    cubic_raw x 5 (by decide)
  have d : 0=D.coeff 3+w.x*M.coeff 3+w.x^2*N.coeff 3+w.x^3*R.coeff 3+
      (L.coeff 3-(if (3:ℕ)=3 then P.coeff 11 else 0))*w.u-w.x*shiftLin w.s w.r U 3 :=
    cubic_raw x 3 (by decide)
  have hy : Centered Y 32 := AffineB.F_top _
  have ht : Centered T 12 := section_center Y w
  obtain ⟨v6,v5,v3,u2,u1,_⟩ := top_three hy ht
  change R.coeff 6=V.coeff 6-2*W.coeff 2 at v6
  change R.coeff 5=V.coeff 5-2*W.coeff 1 at v5
  change R.coeff 3=2*U.coeff 1*U.coeff 2-V.coeff 3 at v3
  change U.coeff 2=V.coeff 6-W.coeff 2 at u2
  change U.coeff 1=V.coeff 5-W.coeff 1 at u1
  norm_num [shiftLin,v6,v5,v3,u1,u2] at a b d
  change Projected V W L P D M N ω w.s w.r w.x w.u
  constructor
  · unfold kCol
    linear_combination a
  · unfold lambdaCol
    linear_combination b/ω
  unfold mixedRow kCol lambdaCol adjustedJ adjustedH
  linear_combination d/ω-W.coeff 2*b/ω-W.coeff 1*a/ω

#print axioms from_original

section
variable {V W L P D M N : K[X]} {ω s r X₀ u e z t : K}

theorem contract {b a c d x : K} (nx : e*x=1)
    (row : 0=d+x*c+x^2*b+x^3*a+u) :
    u*e^3= -a-e*b-e^2*(c+e*d) := by
  have f : e^3*x^3=1 := by rw [←mul_pow,nx,one_pow]
  have g : e^3*x^2=e := by rw [show e^3=e*e^2 by ring,mul_assoc,←mul_pow,nx,one_pow,mul_one]
  have h : e^3*x=e^2 := by rw [pow_succ,mul_assoc,nx,mul_one]
  linear_combination -e^3*row-a*f-b*g-c*h

theorem Projected.normalize (h : Projected V W L P D M N ω s r X₀ u)
    (nx : e*X₀=1) (inv : z*t=1) :
    let k := t*kCol V W
    let H := t*(adjustedH V W/ω)
    let q := lambdaCol V W/ω
    let d := z*r/ω
    let B := u*e^3
    let i := t*(mixedRow W N/ω+8*N.coeff 6)
    let m := s-M.coeff 6-e*D.coeff 6
    let a := -q-e*(N.coeff 5/ω)-e^2*(M.coeff 5/ω+e*(D.coeff 5/ω))
    let b := H-(2*q+8)*k-e*i
    let c := k*d-mixedRow W M/ω-8*M.coeff 6+(q+8)*s-e*(mixedRow W D/ω+8*D.coeff 6)
    B*L.coeff 6= -z*k-e*N.coeff 6+e^2*m ∧
    z*B*(L.coeff 5/ω)=e^2*d+z*a ∧
    B*(adjustedJ W L/ω-P.coeff 11/ω+8*L.coeff 6)=z*b+e^2*c := by
  intro k H q d B i m a b c
  have x6 := contract nx h.six
  have x5 := contract nx h.five
  have x3 := contract nx h.three
  have uk : z*k=kCol V W := by unfold k;rw [←mul_assoc,inv,one_mul]
  have uh : z*H=adjustedH V W/ω := by unfold H;rw [←mul_assoc,inv,one_mul]
  have ui : z*i=mixedRow W N/ω+8*N.coeff 6 := by unfold i;rw [←mul_assoc,inv,one_mul]
  have kd : k*d=kCol V W*(r/ω) := by
    unfold d
    rw [mul_div_assoc]
    linear_combination (r/ω)*uk
  refine ⟨?_,?_,?_⟩
  · unfold B m
    linear_combination x6+uk
  · unfold B d a q
    linear_combination z*x5
  unfold c b B
  rw [kd]
  unfold q
  linear_combination x3+8*x6-uh+(2*(lambdaCol V W/ω)+8)*uk+e*ui

#print axioms contract
#print axioms Projected.normalize
end

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
