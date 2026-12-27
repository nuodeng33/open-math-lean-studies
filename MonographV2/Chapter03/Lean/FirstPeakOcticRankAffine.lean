import FirstPeakOcticRankMixed
import FirstPeakOcticRankNormal
import FirstPeakOcticRankZP
import FirstPeakOcticRankZQ

/-! The two nonzero charts are sufficient. The axis with g = 0, the b = 0 chart, and vanishing auxiliary directions require no computations modulo a prime. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

variable {x t c v u a f s b g r n P Q : K}

theorem Matrix.zero_ninth (m : Matrix x t c 1 u a f s 0 1 r n P Q)
    (sep : P*Q=0) : P=0 ∧ Q=0 := by
  have y : -2-5*x-5*x^2/3+x*r=u := by linear_combination -m.row2
  have z : Matrix x t c 1 (-2-5*x-5*x^2/3+x*r) a f (s-f*r+f*r) 0 1 r n P Q := by
    rw [y,sub_add_cancel]
    exact m
  rcases mul_eq_zero.mp sep with p|q
  · rw [p] at z
    exact ⟨p,Rank.ZQ.erase z⟩
  rw [q] at z
  exact ⟨Rank.ZP.erase z,q⟩

theorem Matrix.reduced (m : Matrix x t c v u a f s b g r n P Q)
    (proj : v≠0 ∨ u≠0) (t0 : (3*t+3)^2≠30) (x0 : x^2+6*x+6≠0)
    (x1 : (2*x+3)^2+3≠0) (act : Axes a f s b g r n P Q) :
    v≠0 ∧ b≠0 ∧ g≠0 ∧ (P≠0 ∨ Q≠0) ∧ Affine x t c := by
  have hv : v≠0 := by
    intro e
    rw [e] at m
    exact m.no_infinite (proj.resolve_left (not_not.mpr e)) t0 x1 act
  have hg : g≠0 := by
    intro e
    rw [e] at m act
    exact m.no_zero_fifth proj t0 x0 x1 act
  have nz : P≠0 ∨ Q≠0 := by
    by_cases p : P=0
    · right
      intro q
      rw [p,q] at m act
      exact m.no_mixed proj t0 x0 x1 act
    exact .inl p
  have hb : b≠0 := by
    intro e
    rw [e] at m
    have y := m.dilate g⁻¹ v⁻¹ (g^2*P) (by field_simp)
    rw [inv_mul_cancel₀ hv,mul_zero,inv_mul_cancel₀ hg] at y
    obtain ⟨p,q⟩ := y.zero_ninth (by rw [mul_assoc,act.separated,mul_zero])
    exact (nz.resolve_right (not_not.mpr q)) ((mul_eq_zero.mp p).resolve_left (pow_ne_zero 2 hg))
  exact ⟨hv,hb,hg,nz,m.affine hv hb hg act.separated nz⟩

#print axioms Matrix.zero_ninth
#print axioms Matrix.reduced
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
