import FirstPoleAxisRealized
import FirstPoleAxisRowFormula
import FirstPoleAxisElim
import FirstPoleTermPlane

/-! If both scaled coefficients are integral the actual division supplies a pair of small remainders. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}
    {x : AffineB.Fiber (target K dst₁)} {c ω : K} {z : Tangent.Axis (ResidueField A)}

namespace Tangent.Link
variable (a : Link A x c ω z)


include a in
theorem quiet
    (ha : A.valuation (((origInput x.val).c-c)*(origInput x.val).x)≤1)
    (hp : A.valuation (((origInput x.val).c-c)*beta x.val)≤1) :
    Nonempty z.Quiet := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := freeFactor x.val c
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let R := Y%ₘT
  let B := AffineB.octic x.val
  let δ := w.c-c
  let α := δ*w.x
  let p := δ*beta x.val
  let f := shadow A ω
  let g := parityGrade A.valuation (A.valuation ω)
  obtain ⟨t,y,v,r,l,_,s⟩ := freeFactor_grades a.hc x a.ht a.h4 a.hd a.he
  have u : g.Good (wbar V W) :=
    (graded_four g (AffineB.F_top _) (freeFactor_center _ _) y t v r).2.2.2.2
  let H := C α*wbar V W+C p
  have ga : g.pure 0 α := ⟨ha,fun i => False.elim (by omega)⟩
  have gp : g.pure 0 p := ⟨hp,fun i => False.elim (by omega)⟩
  have good : g.Good H := g.good_add (g.good_mul (g.constant ga) u) (g.constant gp)
  have ne : δ≠0 := by
    have hh : 1<A.valuation δ := a.hi
    intro h
    rw [h,map_zero] at hh
    exact not_lt_of_ge zero_le_one hh
  have small : A.valuation δ⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ a.hi
  have e : V-B=C δ⁻¹*H := by
    have e0 : V-B=C w.x*wbar V W+C (beta x.val) := free_octic x.val c
    have h0 : H=C δ*(C w.x*wbar V W+C (beta x.val)) := by
      unfold H α p
      rw [map_mul,map_mul,mul_add,mul_assoc]
    rw [e0,h0,←mul_assoc,←map_mul,inv_mul_cancel₀ ne,map_one,one_mul]
  have dec : T=L+V*W := (modByMonic_add_div _ _).symm
  have low : lowSpace ((R+T*H)%ₘB) := actual_scaled_rows x.val c
  obtain ⟨s0,t0,q,n,ds,dt,ev,od⟩ :=
    quiet_relation a.hn a.hs small (AffineB.octic_top _) dec e low s t v r l good
  obtain ⟨deg,top,mid,slope⟩ := shift_data (p:=p) a.hn v r ha
  let j := red A α*(view A ω V 5-view A ω W 1)
  have eq : f H 1=C j := slope
  refine ⟨⟨f H 0,q,n,s0,t0,j,deg,ds,dt,?_,?_,?_,?_,?_⟩⟩
  · rw [show (f H 0).coeff 2=red A α from top,a.v,a.w,shadow_coeff V,shadow_coeff W]
    exact mid
  · rw [show (f H 0).coeff 2=red A α from top,a.d,a.k,shadow_coeff V,shadow_coeff W]
  · rw [a.q,Axis.theta,a.d,a.k,a.v,a.w,show (f H 0).coeff 2=red A α from top]
    simp only [shadow_coeff]
    have c0 : R.coeff 11=α*hOf Y T := free_eleven x.val c
    change view A ω R 11=_
    rw [view,c0,layer_odd _ _ (by decide),mul_div_assoc]
    exact ((reads.of_le ha).mul (theta_data a.hn v r)).2
  · rw [a.r,a.l,a.v]
    exact ev
  rw [a.q,a.h,a.l,a.d,a.v,←eq]
  exact od

#print axioms quiet
end Tangent.Link
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
