import FirstPoleFreeVal
import FirstPoleFreeMultiply
import FirstPoleWideSystem

/-! Map the actual first-pencil equations into the common-scale test. Both errors from the tenth and the seventh projections are exact, with all odd terms divided by the same element. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear

def tenthError (T V W P O : K[X]) (z c s r : K) :=
  e10 T V W P O z (z*s) (z*r)+2*(z*c)*s-W.coeff 2*z*s^2

def seventhError (T V W L P O : K[X]) (t z c s r ω : K) :=
  t*kCol V W*(L.coeff 5/ω)+z*c*(adjustedN V P/ω)-2*s*(L.coeff 5/ω)+
    rem7 T V W P O z (z*s) (z*r)/ω

def combination (W R : K[X]) (ω : K) := mixedRow W R/ω+8*R.coeff 6

def assemble (Y T V W L P O D M N : K[X]) (t z c s r e u ω : K) : Data K :=
  let q := lambdaCol V W/ω
  let k := t*kCol V W
  let H := t*(adjustedH V W/ω)
  let d := z*r/ω
  { e := e, z := z, v := ω^2, f := L.coeff 6, g := L.coeff 5/ω, B := u*e^3
    j := adjustedJ W L/ω, p := P.coeff 11/ω, h := H, n := adjustedN V P/ω
    d := d, R := q-2*d, k := k
    m := s-M.coeff 6-e*D.coeff 6
    i := correction t ω Y V W L
    b := H-(2*q+8)*k-e*(t*combination W N ω)
    c := k*d-mixedRow W M/ω-8*M.coeff 6+(q+8)*s-e*combination W D ω
    a := -q-e*(N.coeff 5/ω)-e^2*(M.coeff 5/ω+e*(D.coeff 5/ω))
    r := tenthError T V W P O z c s r
    s := seventhError T V W L P O t z c s r ω }

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem errors :
    L.coeff 6=ω^2*(z*r/ω)^2+z*tenthError T V W P O z c s r ∧
    adjustedJ W L/ω-P.coeff 11/ω=(lambdaCol V W/ω-2*(z*r/ω))*L.coeff 6+
      z*seventhError T V W L P O t z c s r ω := by
  have a := (h.top.normalized h.inv).2.1
  have b := h.top.row_seven h.div h.oct h.quart h.deg h.inv (h.projected 7 (by decide))
  constructor
  · rw [←mul_pow,mul_div_cancel₀ _ h.ne]
    unfold tenthError
    linear_combination a
  unfold adjustedJ lambdaCol seventhError kCol adjustedN
  linear_combination b/ω-(V.coeff 6-2*W.coeff 2)*(L.coeff 5/ω)*h.inv

theorem assembled [CharZero K] {Y D M N : K[X]} {e u α : K}
    (nx : e*α=1)
    (rows : Projected V W L P D M N ω s r α u)
    (ph : α*(adjustedH V W/ω)=P.coeff 11/ω)
    (pj : α*(adjustedJ W L/ω)=adjustedN V P/ω)
    (nm : N.coeff 6=nSix V W L)
    (l₁ : W.coeff 1=3*ω)
    (eq : Y.coeff 29=3*V.coeff 5+2*W.coeff 1)
    (eu : Y.coeff 23-2*(V.coeff 6+W.coeff 2)*Y.coeff 25=oddCombination V W L P) :
    (assemble Y T V W L P O D M N t z c s r e u ω).Equations := by
  obtain ⟨a,b,d⟩ := rows.normalize nx h.inv
  obtain ⟨z₀,z₁⟩ := errors h
  have q := corrected_second h.ne h.inv l₁ eq eu
  rw [nm] at a
  refine ⟨?_,?_,z₀,z₁,?_,b,d⟩
  · change adjustedJ W L/ω=e*(adjustedN V P/ω)
    rw [←pj,←mul_assoc,nx,one_mul]
  · change e*(P.coeff 11/ω)=z*(t*(adjustedH V W/ω))
    rw [←ph,←mul_assoc,nx,←mul_assoc,h.inv]
  change u*e^3*L.coeff 6= -z*(t*kCol V W)+
    e*((-10*L.coeff 6+80*ω^2-2*(adjustedJ W L/ω)-P.coeff 11/ω)/6+
       z*correction t ω Y V W L)+e^2*(s-M.coeff 6-e*D.coeff 6)
  linear_combination a+e*q

#print axioms errors
#print axioms assembled
end


section
variable [CharZero K] {A : ValuationSubring K}

def originalData (x : AffineB.Labels K) (ω : K) : Data K :=
  let w := origInput x
  let Y := AffineB.F x
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let O := Y%ₘT
  let Q := Y/ₘT
  let U := wbar V W
  let D := shiftR0 Q V
  let M := shiftR1 Q V U
  let N := shiftR2 Q V U
  assemble Y T V W L P O D M N w.t w.t⁻¹ w.c w.s w.r w.x⁻¹ w.u ω

theorem original_expansion (x : AffineB.Labels K) (ω : K) :
    let w := origInput x
    let Y := AffineB.F x
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let O := Y%ₘT
    let Q := Y/ₘT
    let U := wbar V W
    let M := shiftR1 Q V U
    let N := shiftR2 Q V U
    Window A ω T V W L P O w.t w.c w.s w.r w.t⁻¹ →
    M=wbar V W*(L+freeQuot V P)-firstQuot W L*V ∧
    N=wbar V W*secondBase V W L-C (secondHead V W)*V ∧
    Y.coeff 23-2*(V.coeff 6+W.coeff 2)*Y.coeff 25=oddCombination V W L P := by
  intro w Y T V W L P O Q U M N h
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have ht : Centered T 12 := ok.cent
  have q : P+T*V=Q := modByMonic_add_div _ _
  have hp : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ht)
  have ho : O.natDegree≤11 := Nat.le_of_lt_succ (rem_bound ht.monic ht.degree (by decide))
  have p9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ok.P9,ok.P11,mul_assoc]
  obtain ⟨m₀,m₁⟩ := expand_one h.oct h.deg hp q h.div ok.P10 p9
  exact ⟨m₁,(expand_two h.oct h.quart m₀).2,
    high_combination ht h.oct h.quart h.deg hp ho h.div (v_decompose Y T)⟩

theorem original_equations (x : AffineB.Labels K) (ω : K) :
    let w := origInput x
    let Y := AffineB.F x
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let O := Y%ₘT
    Window A ω T V W L P O w.t w.c w.s w.r w.t⁻¹ →
    w.x≠0 → W.coeff 1=3*ω → (originalData x ω).Equations := by
  intro w Y T V W L P O h nx l
  let Q := Y/ₘT
  let U := wbar V W
  let D := shiftR0 Q V
  let M := shiftR1 Q V U
  let N := shiftR2 Q V U
  obtain ⟨_,n,h23⟩ := original_expansion x ω h
  have hy : Centered Y 32 := AffineB.F_top _
  have ht : Centered T 12 := section_center Y w
  have eq : Y.coeff 29=3*V.coeff 5+2*W.coeff 1 := (top_three hy ht).2.2.2.2.2
  have ns : N.coeff 6=nSix V W L := by
    change N=_ at n
    rw [n]
    exact (second_slots h.oct h.quart L).1
  obtain ⟨ph,pj⟩ := original_products x ω
  exact assembled h (inv_mul_cancel₀ nx) (from_original x ω) ph pj ns l eq h23

#print axioms original_expansion
#print axioms original_equations
end

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
