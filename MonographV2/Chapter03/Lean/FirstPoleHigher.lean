import FirstPoleThird

/-! The scale of odd coefficients is determined by the pencil and
three actual entries. The even coefficients keep their unit bound. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (u : Γ)

def parityGrade : Grade K where
  pure i x := v x ≤ 1 ∧ (i%2=1 → v x ≤ u)
  zero _ := by rw [map_zero]; exact ⟨zero_le,fun _ => zero_le⟩
  one := ⟨(map_one v).le,fun h => False.elim (by omega)⟩
  add hx hy := ⟨v.map_add_le hx.1 hy.1,fun h => v.map_add_le (hx.2 h) (hy.2 h)⟩
  neg hx := by rw [Valuation.map_neg];exact hx
  mul {i j x y} hx hy := by
    refine ⟨Six.times_bounded v hx.1 hy.1,?_⟩
    intro h
    rw [map_mul]
    rcases (show i%2=1 ∨ j%2=1 by omega) with a|b
    · exact (mul_le_of_le_one_right zero_le hy.1).trans (hx.2 a)
    · exact (mul_le_of_le_one_left zero_le hx.1).trans (hy.2 b)
  period {i j x} hij hx := ⟨hx.1,fun h => hx.2 (by omega)⟩

section
variable [CharZero K]

theorem from_p11 (g : Grade K) (rat0 : ∀ q:ℚ, g.pure 0 (algebraMap ℚ K q))
    {Y : K[X]} (hy : Centered Y 32) (hY : g.Good Y) (w : RowInput K)
    (ha:g.pure 10 w.a) (hb:g.pure 9 w.b) (hd:g.pure 8 w.d)
    (hf:g.pure 6 w.f) (hg:g.pure 5 w.g)
    (he : g.pure 11 ((pOf Y (sectionT Y w)).coeff 11)) : g.Good (sectionT Y w) := by
  have hT0:g.Good (T0 w):=by
    unfold T0
    exact g.good_add (g.good_add (g.good_add (g.high (by decide)) (g.mono ha)) (g.mono hb)) (g.mono hd)
  have hT1:g.Good (T1 Y w):=
    finite_high_fixL_good g rat0 hy (T0_center w) hY hT0 7 0 (g.zero 7)
  have hT2:g.Good (T2 Y w):=
    finite_high_fixL_good g rat0 hy (T1_center Y w) hY hT1 6 w.f hf
  have hT3:g.Good (T3 Y w):=
    finite_high_fixL_good g rat0 hy (T2_center Y w) hY hT2 5 w.g hg
  have hh4 : hOf Y (T4 Y w)=hOf Y (T3 Y w) := fixP_h hy (T3_center Y w) (by decide) _
  have hh5 : hOf Y (T5 Y w)=hOf Y (T4 Y w) := fixP_h hy (T4_center Y w) (by decide) _
  have hh6 : hOf Y (sectionT Y w)=hOf Y (T5 Y w) := fixP_h hy (T5_center Y w) (by decide) _
  rw [(sectionT_ok hy w).P11,hh6,hh5,hh4] at he
  have hT4 : g.Good (T4 Y w) :=
    finite_high_fixP_good g rat0 hy (T3_center Y w) hY hT3 3 _ (g.period (by decide) he)
  have hT5 : g.Good (T5 Y w) :=
    finite_high_fixP_good g rat0 hy (T4_center Y w) hY hT4 2 0 (g.zero 2)
  have hV := (finite_high_graded_div g hy (T3_center Y w) hY hT3).1
  unfold sectionT
  apply finite_high_fixP_good g rat0 hy (T5_center Y w) hY hT5
  rw [mul_assoc]
  exact g.period (by decide) (g.mul (hV 6) he)

end

variable [Algebra PencilField K]

theorem target_grade (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (hu : v (parameter K) ≤ u) : (parityGrade v u).Good (AffineB.F x.val) := by
  have hy := AffineB.F_top x.val
  intro i
  change v ((AffineB.F x.val).coeff i) ≤ 1 ∧ (i%2=1 → v ((AffineB.F x.val).coeff i) ≤ u)
  by_cases hi : i<31
  · let j : Fin 31 := ⟨i,hi⟩
    change v (values (AffineB.F x.val) j) ≤ 1 ∧ (i%2=1 → v (values (AffineB.F x.val) j) ≤ u)
    rw [(AffineB.output_iff _ _).mp x.property]
    constructor
    · rw [target_eq]; exact hc.bound _
    intro odd
    have hv : v (constants K j) ≤ 1 := hc.bound (C (vars 31 j))
    rw [target,scale,show dst₁ j%2=1 from odd,pow_one,map_mul]
    exact (mul_le_of_le_one_left zero_le hv).trans hu
  by_cases h : i=32
  · subst i
    rw [hy.top,map_one]
    exact ⟨le_rfl,fun h => False.elim (by omega)⟩
  have hz : (AffineB.F x.val).coeff i=0 := by
    by_cases e : i=31
    · subst i; exact hy.prev (by decide)
    exact coeff_eq_zero_above hy.degree.le (by omega)
  rw [hz,map_zero]
  exact ⟨zero_le,fun _ => zero_le⟩

#print axioms parityGrade
#print axioms from_p11
#print axioms target_grade
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
