import FirstPeakOcticMatrix

/-! Projective changes in the finite matrix. Scaling the odd triple by k changes the numerator carried by the P-column by its inverse square. No root of a scalar is chosen. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

variable {x t c v u a f s b g r n P Q : K}

omit [CharZero K] in
theorem Matrix.dilate (m : Matrix x t c v u a f s b g r n P Q)
    (k l P' : K) (h : k^2*P'=P) :
    Matrix x t c (l*v) (l*u) a f s (k*b) (k*g) (k*r) (k*n) P' Q := by
  rw [←h] at m
  constructor
  · linear_combination k*m.row0
  · linear_combination l*m.row1
  · linear_combination k*l*m.row2
  · linear_combination k*l*m.row3
  · linear_combination k*m.row4
  · linear_combination m.row5
  · linear_combination k*m.row6
  · linear_combination k*m.row7
  · linear_combination m.row8
  · linear_combination k*m.row9
  · linear_combination k*m.row10

omit [CharZero K] in
theorem Matrix.unit_odd (m : Matrix x t c v u a f s b 0 r n P Q)
    (hb : b≠0) (hv : v≠0) :
    Matrix x t c 1 (v⁻¹*u) a f s 1 0 (b⁻¹*r) (b⁻¹*n) (b^2*P) Q := by
  have y := m.dilate b⁻¹ v⁻¹ (b^2*P) (by field_simp)
  simpa only [inv_mul_cancel₀ hv,inv_mul_cancel₀ hb,mul_zero] using y

omit [CharZero K] in
theorem Axes.unit_odd (act : Axes a f s b 0 r n P Q) (hb : b≠0) :
    Axes a f s 1 0 (b⁻¹*r) (b⁻¹*n) (b^2*P) Q := by
  refine ⟨.inl one_ne_zero,?_,?_⟩
  · rcases act.other with v|v|v|v|v|v
    · exact .inl v
    · exact .inr (.inl v)
    · exact .inr (.inr (.inl v))
    · exact .inr (.inr (.inr (.inl (mul_ne_zero (inv_ne_zero hb) v))))
    · exact .inr (.inr (.inr (.inr (.inl (mul_ne_zero (pow_ne_zero 2 hb) v)))))
    exact .inr (.inr (.inr (.inr (.inr v))))
  rw [mul_assoc,act.separated,mul_zero]

#print axioms Matrix.dilate
#print axioms Matrix.unit_odd
#print axioms Axes.unit_odd
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! A simultaneous normalization of the two projective directions and the affine u-coordinate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

variable {x t c v u a f s b g r n P Q : K}

omit [CharZero K] in
theorem Matrix.scale_even (m : Matrix x t c v u a f s b g r n P Q) (k : K) :
    Matrix x t c v u (k*a) (k*f) (k*s) b g r (k*n) (k*P) (k*Q) := by
  constructor
  · linear_combination k*m.row0
  · linear_combination k*m.row1
  · exact m.row2
  · linear_combination k*m.row3
  · linear_combination k*m.row4
  · linear_combination k*m.row5
  · exact m.row6
  · linear_combination k*m.row7
  · linear_combination k*m.row8
  · exact m.row9
  · linear_combination k*m.row10

def Affine (x t c : K) : Prop :=
  ∃ u a f s g r n : K, g≠0 ∧
    (Matrix x t c 1 u a f s 1 g r n 1 0 ∨ Matrix x t c 1 u a f s 1 g r n 0 1)

omit [CharZero K] in
theorem Matrix.affine (m : Matrix x t c v u a f s b g r n P Q)
    (hv : v≠0) (hb : b≠0) (hg : g≠0) (sep : P*Q=0)
    (nz : P≠0 ∨ Q≠0) : Affine x t c := by
  have q := m.dilate b⁻¹ v⁻¹ (b^2*P) (by field_simp)
  rw [inv_mul_cancel₀ hv,inv_mul_cancel₀ hb] at q
  have unit := mul_ne_zero (inv_ne_zero hb) hg
  rcases nz with p|y
  · have z := (mul_eq_zero.mp sep).resolve_left p
    have hp := mul_ne_zero (pow_ne_zero 2 hb) p
    have k := q.scale_even (b^2*P)⁻¹
    rw [inv_mul_cancel₀ hp,z,mul_zero] at k
    exact ⟨_,_,_,_,_,_,_,unit,.inl k⟩
  have z := (mul_eq_zero.mp sep).resolve_right y
  have k := q.scale_even Q⁻¹
  rw [inv_mul_cancel₀ y,z,mul_zero,mul_zero] at k
  exact ⟨_,_,_,_,_,_,_,unit,.inr k⟩

#print axioms Matrix.scale_even
#print axioms Matrix.affine
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
