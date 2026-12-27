import FirstPoleAxisRealized
import FirstPoleAxisSlope
import FirstPoleAngles
import FirstPoleOffAxis
import FirstPoleTheta
import FirstPoleFinite

/-! The two kinds of unbounded upper entries directly force one of the two reduced systems. -/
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
theorem upper_slope [CharZero (ResidueField A)] (hx : 1<A.valuation (origInput x.val).x) :
    z.Dominant := by
  let Y := AffineB.F x.val
  let T := freeFactor x.val c
  let j := view A ω (vOf Y T)
  let m := view A ω (wOf Y T)
  let n := view A ω (lOf Y T)
  obtain ⟨hd,hr⟩ := max_le_iff.mp a.he.ge
  obtain ⟨v,l,_⟩ := free_upper_entries x.val c
  obtain ⟨_,k,_,_⟩ := free_difference x.val c
  have data : j 3=j 6*m 1+j 5*m 2-2*m 2*m 1 ∧ n 3=m 2*n 5+m 1*n 6 ∧
      (j 6=2*m 2 ∨ ∃ t : ResidueField A, n 5=t*(j 5-2*m 1)) := by
    simp only [j,m,n,T,Y,view,k,v 3 (by decide),v 5 (by decide),v 6 (by decide),
      l 3 (by decide),l 5 (by decide),l 6 (by decide)]
    obtain ⟨b,h⟩ := high_at_pole a.hc x a.ht hx a.hn hd
    refine ⟨b,h,?_⟩
    rcases rank_at_pole a.hc x a.ht a.h4 hx a.hn hd hr with ⟨r,_⟩|⟨t,_,r,_⟩
    · exact Or.inl r
    exact Or.inr ⟨t,r⟩
  have eq : z.d.coeff 1=z.V.coeff 3*z.k.coeff 0+z.d.coeff 2*z.W.coeff 1-
      2*z.W.coeff 1*z.k.coeff 0 ∧
      z.h.coeff 1=z.W.coeff 1*z.h.coeff 2+z.k.coeff 0*z.L.coeff 3 ∧
      (z.V.coeff 3=2*z.W.coeff 1 ∨ ∃ t : ResidueField A,
        z.h.coeff 2=t*(z.d.coeff 2-2*z.k.coeff 0)) := by
    simp only [a.v,a.k,a.d,a.w,a.h,a.l,shadow_coeff]
    exact data
  obtain ⟨d,s,r⟩ := eq
  refine Or.inr ⟨by unfold Axis.theta;linear_combination d,s,?_⟩
  intro u g
  rcases r with e|⟨t,e⟩
  · exact Or.inl e
  rw [g,u,(z.low_direction u g).2.2.1,mul_zero,sub_zero,mul_zero] at e
  exact (one_ne_zero e).elim

include a in
theorem upper_constant (hx : A.valuation (origInput x.val).x≤1)
    (hu : 1<A.valuation (origInput x.val).u) : z.Dominant := by
  let Y := AffineB.F x.val
  let T := freeFactor x.val c
  let P := pOf Y T
  let V := vOf Y T
  have z11 : view A ω P 11=0 := by
    have t : Centered V 8 := v_top (AffineB.F_top _) (freeFactor_center _ _)
    have e : view A ω P 11=view A ω P 8*view A ω V 11 :=
      pole_quotient a.hc x a.ht a.h4 a.hd a.hn a.he a.hs a.hi 11 (by decide)
    rw [e]
    simp only [view,coeff_eq_zero_above t.degree.le (by decide : 8 < 11),layer_zero,mul_zero]
  obtain ⟨hd,hr⟩ := max_le_iff.mp a.he.ge
  obtain ⟨_,l,_⟩ := free_upper_entries x.val c
  obtain ⟨_,_,_,p⟩ := free_difference x.val c
  obtain ⟨_,_,_,f,b,h⟩ := free_top_columns a.hc x a.ht a.hn hd
  have vanish (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :=
    (reads.of_lt (vertical_cut a.hc x a.ht a.h4 hx hu a.hn hd hr i hi)).2
  have eq : z.L.coeff 3=0 ∧ z.h.coeff 2=0 ∧ z.h.coeff 1=view A ω P 11 := by
    rw [a.l,a.h,shadow_coeff,shadow_coeff,shadow_coeff]
    change view A ω (lOf Y T) 6=0 ∧ view A ω (lOf Y T) 5=0 ∧ view A ω (lOf Y T) 3=view A ω P 11
    simp only [P,T,Y,view,p,l 3 (by decide),l 5 (by decide),l 6 (by decide)]
    exact ⟨f.symm.trans (vanish 6 (by decide)),b.symm.trans (vanish 5 (by decide)),
      sub_eq_zero.mp (h.symm.trans (vanish 3 (by decide)))⟩
  rw [z11] at eq
  exact Or.inl eq

#print axioms upper_slope
#print axioms upper_constant
end Tangent.Link
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
