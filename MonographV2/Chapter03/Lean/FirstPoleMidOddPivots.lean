import FirstPoleMidPivots

/-! Solve the three lower entries of the adjusted divisor. The last
relation recovers the missing even coefficient of the octic unless
the top odd entry is zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

namespace PairRows.Frame
variable {E : Type} [Field E] [CharZero E]
  {D : IntermediateField ℚ E}

theorem left_slot {a b c : E} (e : a+b=c) (hb : b∈D) (hc : c∈D) : a∈D := by
  have t := D.sub_mem hc hb
  rwa [←e,add_sub_cancel_right] at t

theorem right_slot {a b c : E} (e : a=b+c) (ha : a∈D) (hb : b∈D) : c∈D := by
  have t := D.sub_mem ha hb
  rwa [e,add_sub_cancel_left] at t

theorem read_slots (z : Frame E)
    (q2 : z.q.coeff 2∈D) (q3 : z.q.coeff 3∈D)
    (h2 : z.h.coeff 2∈D) (g : written D z.g) (f : written D z.f)
    (b2 : z.b.coeff 2∈D) (b3 : z.b.coeff 3∈D) (r : written D z.r) :
    z.h.coeff 1∈D ∧ z.q.coeff 1∈D ∧ z.h.coeff 0∈D ∧
      (z.h.coeff 2≠0 → z.b.coeff 1∈D) := by
  have u1 : z.u.coeff 1∈D := z.u_one ▸ q3
  have u0 := right_slot z.u_zero (D.add_mem q2 (D.mul_mem q3 (g 1))) (D.mul_mem b3 u1)
  have v0 : z.v.coeff 0∈D := z.v_zero ▸ h2
  have h1 : z.h.coeff 1∈D := by
    have e := z.next_odd
    rw [add_assoc] at e
    exact left_slot e (D.add_mem (D.mul_mem h2 (g 1)) (D.mul_mem q3 (f 0)))
      (D.add_mem (D.mul_mem (r 2) u1) (D.mul_mem b3 v0))
  have q1 : z.q.coeff 1∈D := by
    have e := z.next_even
    rw [add_assoc] at e
    exact left_slot e (D.add_mem (D.mul_mem q2 (g 1)) (D.mul_mem q3 (g 0)))
      (D.add_mem (D.mul_mem b2 u1) (D.mul_mem b3 u0))
  have h0 : z.h.coeff 0∈D := by
    have e := z.last_two
    rw [add_assoc,add_assoc] at e
    exact left_slot e (D.add_mem (D.mul_mem h1 (g 1))
      (D.add_mem (D.mul_mem h2 (g 0)) (D.mul_mem q2 (f 0))))
      (D.add_mem (D.add_mem (D.mul_mem (r 1) u1) (D.mul_mem (r 2) u0))
        (D.mul_mem b2 v0))
  refine ⟨h1,q1,h0,?_⟩
  intro h
  have p := right_slot z.last_one
    (D.add_mem (D.add_mem (D.mul_mem h0 (g 1)) (D.mul_mem h1 (g 0))) (D.mul_mem q1 (f 0)))
    (D.add_mem (D.mul_mem (r 0) u1) (D.mul_mem (r 1) u0))
  have t := D.div_mem p v0
  have hn : z.v.coeff 0≠0 := by rw [←z.v_zero];exact h
  rw [mul_div_cancel_right₀ _ hn] at t
  exact t

#print axioms read_slots
end PairRows.Frame
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
