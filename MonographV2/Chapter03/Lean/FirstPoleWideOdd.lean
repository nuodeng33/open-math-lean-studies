import FirstPoleWideRatio

/-! A scalar cancellation for the two odd projected rows. It retains the scale of the shift even when its residue is zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {A : ValuationSubring K}

theorem odd_slot {F w V R S r J L Z U : K}
    (hZ : A.valuation Z<1) (nz : Z≠0) (hu : A.valuation U≤1)
    (v : A.valuation V≤1) (r0 : A.valuation R≤1) (s : A.valuation S≤1)
    (j : A.valuation J≤1) (nr : A.valuation r≤1)
    (w0 : A.valuation (w/Z)<1) (l : A.valuation (L/Z)<1)
    (eq : F+w*V=Z^2*R+Z*(S-r)-U*(Z*J+L)) :
    reads A (F/Z) (red A S-red A r-red A U*red A J) := by
  have z : F/Z=Z*R+(S-r)-U*(J+L/Z)-(w/Z)*V := by
    field_simp
    linear_combination eq
  rw [z]
  have e := (((reads.of_lt hZ).mul (reads.of_le r0)).add
    ((reads.of_le s).sub (reads.of_le nr))).sub
      ((reads.of_le hu).mul ((reads.of_le j).add (reads.of_lt l)))
  simpa only [zero_mul,zero_add,add_zero,sub_zero] using
    e.sub ((reads.of_lt w0).mul (reads.of_le v))

theorem odd_vanish {F Z : K} {b : ResidueField A}
    (hZ : A.valuation Z<1) (nz : Z≠0) (h : reads A (F/Z) b) :
    A.valuation F<1 := by
  have t := h.1
  rw [map_div₀] at t
  exact ((div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr nz))).mp t).trans_lt hZ

theorem small_linear {s t ω w : K} (ht : 1<A.valuation t)
    (hn : ω≠0) (k : A.valuation (s*w)≤A.valuation ω) :
    A.valuation (w/ω/(t/s))<1 := by
  have p : 0<A.valuation ω := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn)
  have f : A.valuation (s*w/ω)≤1 := by rw [map_div₀];exact (div_le_one₀ p).mpr k
  have z : w/ω/(t/s)=s*w/ω/t := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [z,map_div₀]
  exact (div_lt_one₀ (zero_lt_one.trans ht)).mpr (f.trans_lt ht)

#print axioms odd_slot
#print axioms odd_vanish
#print axioms small_linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
