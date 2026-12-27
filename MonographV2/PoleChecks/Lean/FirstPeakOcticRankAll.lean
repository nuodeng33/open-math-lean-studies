import FirstPeakOcticRankHQEliminate
import FirstPeakOcticRankHPEliminate
import FirstPeakOcticRankAffine

/-! Exclude both nonzero auxiliary columns of the affine octic test in characteristic zero. These two identities do not use a number-field specialization or a residue-degree assumption. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 2300000
set_option maxRecDepth 48000
variable {K : Type} [Field K] [CharZero K] {x t c v u a f s b g r n P Q : K}

theorem no_affine (h : Affine x t c) : False := by
  obtain ⟨u,a,f,s,g,r,n,_,m|m⟩ := h
  · have d : Matrix x t c 1 u a (f-g*a+g*a) (s-r*a+r*a) 1 g r
        (n+120*a-120*a) 1 0 := by
      rw [sub_add_cancel,sub_add_cancel,add_sub_cancel_right]
      exact m
    exact one_ne_zero (Rank.HP.erase d)
  have d : Matrix x t c 1 u a (f-g*a+g*a) (s-r*a+r*a) 1 g r
      (n+120*a-120*a) 0 1 := by
    rw [sub_add_cancel,sub_add_cancel,add_sub_cancel_right]
    exact m
  exact one_ne_zero (Rank.HQ.erase d)

theorem Matrix.impossible (m : Matrix x t c v u a f s b g r n P Q)
    (proj : v≠0 ∨ u≠0) (t0 : (3*t+3)^2≠30) (x0 : x^2+6*x+6≠0)
    (x1 : (2*x+3)^2+3≠0) (act : Axes a f s b g r n P Q) : False :=
  no_affine (m.reduced proj t0 x0 x1 act).2.2.2.2

#print axioms no_affine
#print axioms Matrix.impossible
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
