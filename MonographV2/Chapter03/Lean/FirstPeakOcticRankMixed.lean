import FirstPeakOcticRankNull
import FirstPeakOcticRankBQ
import FirstPeakOcticRankBP
import FirstPeakOcticRankNormal
import FirstPeakOcticRankR
import FirstPeakOcticRankC

/-! Full exclusion of the finite chart with vanishing fifth odd direction. The two auxiliary coefficients are allowed to vanish simultaneously. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

variable {x t c v u a f s b r n P Q : K}

theorem Matrix.erase_aux (m : Matrix x t c 1 u a f s 1 0 r n P Q)
    (sep : P*Q=0) : P=0 ∧ Q=0 := by
  have k : Matrix x t c 1 u a f (s-a*r+a*r) 1 0 r ((n+120*a)-120*a) P Q := by
    rw [sub_add_cancel,add_sub_cancel_right]
    exact m
  rcases mul_eq_zero.mp sep with p|q
  · rw [p] at k
    exact ⟨p,Rank.BQ.erase k⟩
  rw [q] at k
  exact ⟨Rank.BP.erase k,q⟩

theorem Matrix.no_unit (m : Matrix x t c 1 u a f s 1 0 r n P Q)
    (x0 : x^2+6*x+6≠0) (act : Axes a f s 1 0 r n P Q) : False := by
  obtain ⟨zp,zq⟩ := m.erase_aux act.separated
  rw [zp,zq] at m
  have zn : n= -120*a := by
    apply mul_left_cancel₀ x0
    have e := m.zero
    unfold H T at e
    linear_combination -6*e
  rw [zn] at m
  have zf : f=0 := Rank.Null.erase (x:=x) (t:=t) (c:=c) (r:=r) (a:=a) (u:=u) (s:=s-a*r) (by
    rw [sub_add_cancel]
    exact m)
  have free : a≠0 ∨ s≠0 := by
    by_cases z : a=0
    · right
      simpa [z,zf,zn,zp,zq] using act.other
    exact .inl z
  rw [zf] at m
  apply zero_axis (t:=t) (c:=c) (r:=r) one_ne_zero free
  · linear_combination m.row4
  · linear_combination m.row5
  · linear_combination m.row6
  · linear_combination m.row7
  · linear_combination m.row8
  linear_combination m.row9

theorem Matrix.no_zero_fifth (m : Matrix x t c v u a f s b 0 r n P Q)
    (proj : v≠0 ∨ u≠0) (t0 : (3*t+3)^2≠30) (x0 : x^2+6*x+6≠0)
    (x1 : (2*x+3)^2+3≠0) (act : Axes a f s b 0 r n P Q) : False := by
  by_cases hv : v=0
  · rw [hv] at m
    exact m.no_infinite (proj.resolve_left (not_not.mpr hv)) t0 x1 act
  have hb := (m.not_vertical t0 act).resolve_right (not_not.mpr rfl)
  exact (m.unit_odd hb hv).no_unit x0 (act.unit_odd hb)

#print axioms Matrix.erase_aux
#print axioms Matrix.no_unit
#print axioms Matrix.no_zero_fifth
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! The odd rank-one condition is available without any nonvanishing assumption on b. Its exact four-coordinate certificate forces proportionality. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Rank
variable {x t c a f s b r h : K}

theorem parallel (m : System x t c a f s b r h) (t0 : (3*t+3)^2≠30) :
    a=0 ∧ s=0 := by
  have ha : a=0 := by
    by_contra z
    exact z (R.erase m (defect m z))
  refine ⟨ha,?_⟩
  obtain ⟨_,p,q⟩ := parallel_rows m
  rw [ha,mul_zero,zero_add] at p q
  by_contra d
  exact t0 (displacement_only d p q)

theorem cut_down {n : K} (m : Matrix x t c 1 h a f s b 1 r n 0 0)
    (t0 : (3*t+3)^2≠30) : a=b*f ∧ s=f*r := by
  obtain ⟨e,j⟩ := parallel (restore m) t0
  exact ⟨sub_eq_zero.mp e,sub_eq_zero.mp j⟩

#print axioms parallel
#print axioms cut_down
end Rank
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! No nonzero direction survives in the chart where both forcing columns vanish. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

variable {x t c v u a f s b g r n : K}

theorem Matrix.parallel_zero (m : Matrix x t c 1 u a f s b 1 r n 0 0)
    (t0 : (3*t+3)^2≠30) : a=0 ∧ f=0 ∧ s=0 ∧ n=0 := by
  have p := Rank.restore m
  obtain ⟨da,ds⟩ := Rank.parallel p t0
  rw [da,ds] at p
  have j := Rank.C.erase p
  have y := m.zero
  unfold H T at y
  have z : f=0 := by
    linear_combination 3*y/2+(x^2+6*x+6)*j/4
  rw [z,mul_zero,sub_zero] at da
  rw [z,zero_mul,sub_zero] at ds
  rw [da] at j
  exact ⟨da,z,ds,by linear_combination j⟩

theorem Matrix.no_mixed (m : Matrix x t c v u a f s b g r n 0 0)
    (proj : v≠0 ∨ u≠0) (t0 : (3*t+3)^2≠30) (x0 : x^2+6*x+6≠0)
    (x1 : (2*x+3)^2+3≠0) (act : Axes a f s b g r n 0 0) : False := by
  by_cases hv : v=0
  · rw [hv] at m
    exact m.no_infinite (proj.resolve_left (not_not.mpr hv)) t0 x1 act
  by_cases hg : g=0
  · rw [hg] at m act
    exact m.no_zero_fifth proj t0 x0 x1 act
  have y := m.dilate g⁻¹ v⁻¹ 0 (mul_zero _)
  rw [inv_mul_cancel₀ hv,inv_mul_cancel₀ hg] at y
  obtain ⟨da,df,ds,dn⟩ := y.parallel_zero t0
  have zn := (mul_eq_zero.mp dn).resolve_left (inv_ne_zero hg)
  have e := act.other
  simp [da,df,ds,zn] at e

#print axioms Matrix.parallel_zero
#print axioms Matrix.no_mixed
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
