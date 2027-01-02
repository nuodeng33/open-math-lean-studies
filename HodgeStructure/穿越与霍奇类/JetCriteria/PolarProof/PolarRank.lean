import PolarSigns

namespace Polar
variable {K I J : Type*} [Field K]

def cross (a b : I → J → K) (x y : I) (i j : J) :=
  a x i * b y j - a y i * b x j

def minor (a : I → J → K) (x y : I) (i j : J) :=
  a x i * a y j - a y i * a x j

theorem eliminate (a b : I → J → K) (x y : I) (i j u : J) :
    a x j * cross a b x y i u - a x i * cross a b x y j u =
      minor a x y i j * b x u := by
  unfold minor cross
  ring

theorem visible (a b : I → J → K)
    (h : ∀ x y i j, cross a b x y i j = 0)
    (x y : I) (i j : J) (indep : minor a x y i j ≠ 0) :
    ∀ z u, b z u = 0 := by
  have bx (u : J) : b x u = 0 := by
    have e := eliminate a b x y i j u
    rw [h, h, mul_zero, mul_zero, sub_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left indep
  have pivot : ∃ t, a x t ≠ 0 := by
    by_cases e : a x i = 0
    · refine ⟨j,fun g => indep ?_⟩
      simp [minor,e,g]
    · exact ⟨i,e⟩
  intro z u
  obtain ⟨t,ht⟩ := pivot
  have e := h x z t u
  rw [cross,bx,mul_zero,sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_left ht

end Polar
