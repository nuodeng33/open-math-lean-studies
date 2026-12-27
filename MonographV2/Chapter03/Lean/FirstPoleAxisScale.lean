import FirstPoleAngles

/-! The two projective choices of odd direction can be realized
by elements of the valued field. Keep the same value of the scale
and change the representative only by a unit. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [Algebra PencilField K]
    {A : ValuationSubring K}

namespace Tangent
theorem change_scale (hc : CenteredAtZero A.valuation)
    {ω a b : K} (hn : ω≠0) (ha : A.valuation a≤A.valuation ω)
    (hb : A.valuation b≤A.valuation ω) :
    ∃ u : K, u≠0 ∧ A.valuation u=A.valuation ω ∧
      (red A (a/u)= -2 ∨ (red A (a/u)=0 ∧ (red A (b/u)=1 ∨ red A (b/u)=0))) := by
  have pos := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn)
  have nonzero (s : K) (h : A.valuation s=A.valuation ω) : s≠0 :=
    A.valuation.ne_zero_iff.mp (pos.trans_eq h.symm).ne'
  rcases ha.eq_or_lt with e|le
  · have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
    have v : A.valuation (a/(-2))=A.valuation ω := by
      rw [map_div₀,A.valuation.map_neg,two,div_one,e]
    refine ⟨_,nonzero _ v,v,Or.inl ?_⟩
    rw [show a/(a/(-2))= -2 by rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (nonzero _ e)]]
    have h1 : reads A 1 1 := ⟨(map_one _).le,red_one _⟩
    have h0 : reads A 0 0 := ⟨by simp,red_zero _⟩
    simpa only [zero_sub,mul_one] using (h0.sub h1.twice).2
  have small (x y : K) (h : A.valuation x<A.valuation ω) (v : A.valuation y=A.valuation ω) :
      red A (x/y)=0 := by
    refine (reads.of_lt ?_).2
    rw [map_div₀,v]
    exact (div_lt_one₀ pos).mpr h
  rcases hb.eq_or_lt with e|l
  · refine ⟨b,nonzero _ e,e,Or.inr ⟨small _ _ le e,Or.inl ?_⟩⟩
    rw [div_self (nonzero _ e),red_one]
  exact ⟨ω,hn,rfl,Or.inr ⟨small _ _ le rfl,Or.inr (small _ _ l rfl)⟩⟩

#print axioms change_scale
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
