import FirstPoleRescale

/-! Two integer Bézout identities for the ninth constant pole. No affine variable is inverted. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000


variable {K : Type} [Field K] [CharZero K]

theorem nine_bezout (f g t : K)
    (e6 : (1/3-f^2/60+f^3/1800)*g^2+2*t*f=0)
    (e5 : 22-40*f/3+5*f^2/3+(f^2/1800-f^3/5400)*g^3+2*t*g=0)
    (e3 : (1-2*f/3+5*f^2/36-17*f^3/1800)*g^2+2*t*(3*f-20)=0)
    (o : 64800-118800*f+36000*f^2-3000*f^3+(-600+90*f^2-18*f^3+f^4)*g^3=0) :
    False := by
  have bg : (600-90*f^2+18*f^3-f^4)*g^2=0 := by
    linear_combination 90*f*e3-90*(3*f-20)*e6
  have c : 64800-118800*f+36000*f^2-3000*f^3=0 := by linear_combination o+g*bg
  rcases mul_eq_zero.mp bg with b|b
  · have e : (1344326400:K)=0 := by
      linear_combination (-169932-40042*f+16848*f^2-1179*f^3)*c+
        (20593200-29322000*f+3537000*f^2)*b
    norm_num at e
  · have r : g=0 := sq_eq_zero_iff.mp b
    rw [r] at e5
    have a : -118800*f+72000*f^2-9000*f^3=0 := by linear_combination -5400*f*e5
    have e : (8748000:K)=0 := by
      linear_combination (-585+675*f-100*f^2)*a+(135-825*f+300*f^2)*c
    norm_num at e

#print axioms nine_bezout
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
