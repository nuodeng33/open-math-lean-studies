import FirstPoleAxisRead
import FirstPoleAxisSlots
import FirstPoleAxisRegular
import FirstPoleAxisRealized
import FirstPoleUpperCommon

/-! At a pole of the scaled slope, use the small remainder before reducing. The resulting frame comes from the actual shifted octic. -/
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
theorem slope_dominates (hx : A.valuation (origInput x.val).x≤1)
    (ha : 1 < A.valuation (((origInput x.val).c-c)*(origInput x.val).x))
    (hb : A.valuation (((origInput x.val).c-c)*beta x.val) ≤
       A.valuation (((origInput x.val).c-c)*(origInput x.val).x)) :
    ∃ y : PairRows.Frame (ResidueField A), z.Aligned y (red A (origInput x.val).x) := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := freeFactor x.val c
  let V := vOf Y T
  let W := wOf Y T
  let R := Y%ₘT
  let δ := w.c-c
  let α := δ*w.x
  let p := δ*beta x.val
  let g := parityGrade A.valuation (A.valuation ω)
  obtain ⟨t,y,v,r,l,_,s⟩ := freeFactor_grades a.hc x a.ht a.h4 a.hd a.he
  have u : g.Good (wbar V W) :=
    (graded_four g (AffineB.F_top _) (freeFactor_center _ _) y t v r).2.2.2.2
  let b := p/α
  have ap : 0<A.valuation α := zero_lt_one.trans ha
  have an : α≠0 := A.valuation.ne_zero_iff.mp ap.ne'
  have inv : A.valuation α⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ha
  have h : A.valuation b≤1 := by
    unfold b
    rw [map_div₀]
    exact (div_le_one₀ ap).mpr hb
  have tc : Centered T 12 := freeFactor_center _ _
  have hr : R.natDegree≤11 := Nat.le_of_lt_succ (rem_bound tc.monic tc.degree (by decide))
  obtain ⟨eq,dq,low⟩ := large_reduction x.val c an
  obtain ⟨gg,gb,gq,m,n,o,r',e,j⟩ := shifted_rows a.hn a.hs hx h v r l u eq
  obtain ⟨w',q0,q1,g0,g1,b0,b1⟩ :=
    shadow_frame a.hn a.hs inv (AffineB.octic_top _) (shiftPair_top _ _ _) dq hr low gb gg s gq
  have et : z.d.coeff 1=z.V.coeff 3*z.k.coeff 0+z.d.coeff 2*z.W.coeff 1-
      2*z.W.coeff 1*z.k.coeff 0 := by
    simp only [a.v,a.d,a.w,a.k,shadow_coeff]
    exact third_slot_at_product a.hn x.val c ha v r s
  refine ⟨w',⟨by unfold Axis.theta;linear_combination et,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [g0,a.v,a.w];exact m
  · rw [g1,a.d,a.k];exact n
  · rw [b0,a.v,g0];exact o
  · rw [b1,a.d,g1];exact r'
  · rw [q0,a.l,b0,a.w,g0];exact e
  rw [q1,a.h,b1,a.k,g0,a.w,g1];exact j

#print axioms slope_dominates
end Tangent.Link
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
