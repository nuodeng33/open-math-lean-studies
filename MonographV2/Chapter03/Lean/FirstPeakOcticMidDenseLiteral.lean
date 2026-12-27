import FirstPeakOcticMidDenseTail
/-! The projection theorem keeps the printed sparse residual lists.
An equality of integer lists after clearing one common denominator
suffices over the original commutative rational algebra. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.Dense
open MF25.ReflectionSixthPacket Source Source.Calc RatJet Integer Fast
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 68000

theorem separate {d : ℚ} {a b : Expr} {t : IP} {p q : RP} (hd : d≠0)
    (main : Code d a t) (ct : Expr.agrees 0 b (.lit p)=true)
    (c : scaleRat d (mergeRat p q)=Integer.rat t) : Agrees a (b+Expr.lit q) := by
  intro F _ _ x hx
  have e := main x hx
  rw [←Fast.scalar_rat,←c,evalR_scale,evalR_merge] at e
  have eq : algebraMap ℚ F d*a.read x=algebraMap ℚ F d*(b+Expr.lit q).read x := by
    rw [Expr.read_add,Expr.eq_of_agrees x hx ct]
    exact e.symm
  have r := congrArg (algebraMap ℚ F d⁻¹ * ·) eq
  rw [←mul_assoc,←mul_assoc,←map_mul,inv_mul_cancel₀ hd,map_one,one_mul,one_mul] at r
  exact r

#print axioms separate
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.Dense
