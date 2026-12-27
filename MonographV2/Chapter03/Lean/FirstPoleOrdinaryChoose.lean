import FirstPoleHiddenCoeffs
import FirstPoleOrdinaryCases

/-! Separate the two projective choices for the tangent vector at
a slope pole. In the vertical case the fifth remainder entry is
itself the missing coefficient, so the high equation determines it. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

open MultiplicationBudget.BReflection.QuarterRank
variable {E : Type} [Field E] [CharZero E]

namespace Tangent.Front
variable (z : Front E)

theorem stays_constant (b : z.d.coeff 2=0) (g : z.h.coeff 2=0)
    (n : z.h.coeff 1=0) : z.H.natDegree=0 := by
  have e : z.H.natDegree≤0 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases a : i≤4
    · interval_cases i
      · rw [z.odd1,z.third_odd,z.second_odd,z.first_odd,b,g,n]; ring
      · rw [z.odd2,z.third_odd,z.second_odd,z.first_odd,b,g]; ring
      · rw [z.odd3,z.second_odd,z.first_odd,b]; ring
      · rw [z.odd4,z.first_odd,b]; ring
    exact coeff_eq_zero_above z.da (by omega)
  omega

def G₀ := intercept (z.V.coeff 3) (z.V.coeff 2) (z.V.coeff 1)
  (z.W.coeff 1) (z.W.coeff 0)

theorem choices (r : z.Restricted) (hn : 0<z.H.natDegree) :
    (z.d.coeff 2≠0 ∧ z.L.coeff 3=0 ∧ z.h.coeff 2=0 ∧
      z.h.coeff 1= -z.d.coeff 2*z.G₀) ∨
    (z.V.coeff 3=2*z.W.coeff 1 ∧ z.h.coeff 1=z.W.coeff 1*z.h.coeff 2 ∧
     ((z.d.coeff 2≠0 ∧ z.L.coeff 3=0) ∨ (z.d.coeff 2=0 ∧ z.h.coeff 2≠0))) := by
  rcases r with ⟨f,g,n⟩|⟨theta,n,rank⟩
  · have e := z.top_remainder
    rw [f,g,←n] at e
    have t : z.h.coeff 1= -z.d.coeff 2*z.G₀ := by
      unfold G₀
      linear_combination e/3
    refine Or.inl ⟨?_,f,g,t⟩
    intro b
    exact hn.ne' (z.stays_constant b g (by rw [t,b];ring))
  right
  by_cases b : z.d.coeff 2=0
  · have k : z.k.coeff 0=0 := by rw [z.first_odd,b];ring
    rw [k,zero_mul,add_zero] at n
    have g : z.h.coeff 2≠0 := by
      intro e
      exact hn.ne' (z.stays_constant b e (by rw [n,e,mul_zero]))
    refine ⟨?_,n,Or.inr ⟨b,g⟩⟩
    rcases rank with t|⟨_,_,t⟩
    · exact t.1
    exact False.elim (g (by rw [t,b,k];ring))
  have a : z.V.coeff 3=2*z.W.coeff 1 := by
    have e : 5/2*z.d.coeff 2*(z.V.coeff 3-2*z.W.coeff 1)=0 := by
      rw [←z.leading_slope,theta]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) b))
  have f : z.L.coeff 3=0 := by
    rcases rank with ⟨_,hh⟩|⟨_,hh,_⟩
    · rw [z.first_odd] at hh
      exact False.elim (b (by linear_combination hh/4))
    rw [hh,a,sub_self,mul_zero]
  rw [f,mul_zero,add_zero] at n
  exact ⟨a,n,Or.inl ⟨b,f⟩⟩

#print axioms stays_constant
#print axioms choices
end Tangent.Front
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
