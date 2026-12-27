import FirstPoleHorizontalThirdMap
import FirstPoleHorizontalLowerMap

/-! Collect the two first-order limits and all bounded quotient coefficients. The condition that the ratio avoids two polynomials is isolated for the odd-degree place argument. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6850000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

namespace FiberRows
variable [CharZero K] {A : ValuationSubring K} {a : FiberRows K}

variable (c : a.Inputs A)
include c

variable [CharZero (ResidueField A)]

theorem Inputs.limits
    (ratio : A.valuation (a.d/a.q)≤1 →
      let i := red A (a.d/a.q)
      3*i^2+i+5≠0 ∧ 9*i^4-3*i^3+22*i^2-2*i+10≠0) :
    a.point.Limits A (a.vf A) (a.vD A) (a.vI A) (a.vU A) := by
  obtain ⟨_,nd,nq,r,_⟩ := c.sys.scales
  obtain ⟨r₀,s₀,y⟩ := c.r_values
  obtain ⟨k,l,m,i⟩ := c.entry_corrections
  obtain ⟨n,j⟩ := c.n_correction
  obtain ⟨v,w⟩ := c.quotient_bounded c.Dg
  obtain ⟨b,d⟩ := c.quotient_bounded c.Mg
  obtain ⟨z,u⟩ := c.quotient_bounded c.Ng
  obtain ⟨f,h⟩ := c.r₆_bound
  have small := square_read (reads.of_lt c.win.small)
  have h₀ : reads A a.point.v 0 := carry small rfl (by ring)
  have neg {x : K} (h : A.valuation x≤1) : A.valuation (-x)≤1 := by
    rw [A.valuation.map_neg]
    exact h
  have sep : a.vf A=0 → (a.vD A=0 → a.vI A≠0) ∧ (a.vI A=0 → a.vU A≠0) := by
    intro g
    exact ⟨fun v w => c.sep g (Or.inl ⟨v,w⟩),fun v w => c.sep g (Or.inr (Or.inr ⟨v,w⟩))⟩
  refine ⟨nd,nq,c.read_d,reads.of_lt c.q,h₀,r,c.read_x,c.read_f,c.read_D,c.read_k,
    c.read_lambda,c.read_p,c.read_j,c.read_h,c.read_n,r₀,s₀,y,k,l,m,n,c.t_value,
    v,w,neg b,neg d,neg z,neg u,f,h,c.read_N,c.ej,c.en,c.high_B,ratio,sep,
    fun e => (i e).1,fun e => (i e).2,j,fun e => (c.quotient_values e).1,
    fun e => (c.quotient_values e).2.1,fun e => (c.quotient_values e).2.2,
    c.a_residue,?_,?_,c.rough_t,carry (c.read_g.mul c.low_a) rfl (by ring)⟩
  · intro ρ r s F n m d q b
    exact c.next_t d q n m b
  intro ρ r s F i n m d q b
  exact c.next_a d q i n m b

#print axioms Inputs.limits
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
