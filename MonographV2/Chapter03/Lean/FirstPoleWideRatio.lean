import FirstPoleDirection

/-! The sixth pivot in the enlarged quadratic window is a unit. This bounds the ratio and determines its residue. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {A : ValuationSubring K}

theorem triple {x : K} {b : ResidueField A} (h : reads A x b) : reads A (3*x) (3*b) := by
  rw [show (3:K)*x=2*x+x by ring,show (3:ResidueField A)*b=2*b+b by ring]
  exact h.twice.add h

theorem three : reads A (3:K) 3 := by
  have a : reads A (1:K) 1 := ⟨(map_one _).le,red_one _⟩
  simpa only [mul_one] using triple a

theorem val_unit {x : K} {a : ResidueField A} (h : reads A x a) (ha : a≠0) :
    A.valuation x=1 := by
  refine le_antisymm h.1 (le_of_not_gt ?_)
  intro f
  exact ha (h.2.symm.trans (reads.of_lt f).2)

theorem base_pivot [CharZero (ResidueField A)] {F b R S J Z U : K} {f : ResidueField A}
    (u : reads A F f) (l : A.valuation b < 1) (r : A.valuation R≤1)
    (s : A.valuation S≤1) (j : A.valuation J≤1) (h : A.valuation Z<1)
    (e : F+b=Z^2*R+Z*S-U*(Z*J+3)) :
    A.valuation U≤1 ∧ f= -3*red A U := by
  have z := reads.of_lt h
  have pivot : reads A (Z*J+3) 3 := by
    simpa only [zero_mul,zero_add] using (z.mul (reads.of_le j)).add three
  have k := val_unit pivot (by norm_num)
  have r0 : reads A (Z^2*R+Z*S) 0 := by
    rw [pow_two]
    simpa only [zero_mul,zero_add] using
      ((z.mul z).mul (reads.of_le r)).add (z.mul (reads.of_le s))
  have left : reads A (F+b) f := by simpa only [add_zero] using u.add (reads.of_lt l)
  have bd := (r0.sub left).1
  rw [e,sub_sub_cancel,map_mul,k,mul_one] at bd
  have w := (r0.sub ((reads.of_le bd).mul pivot)).2
  rw [←e,left.2] at w
  exact ⟨bd,by linear_combination w⟩

#print axioms base_pivot
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
