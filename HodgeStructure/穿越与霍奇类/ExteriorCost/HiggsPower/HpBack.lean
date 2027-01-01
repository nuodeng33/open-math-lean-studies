import HpQuad

namespace HiggsPower

variable {K : Type*} [Field K]

def Hit (r s t x y z w : K) : Prop :=
  y^2 = energy t x ∧ z^2 = energy t (r*x) ∧ w^2 = energy t (s*x)

def recoverX (r y z : K) := remnant r y z / slope r
def recoverT (x y : K) := (y^2-x-1)/x^3

theorem fromThree (r s t x y z w : K) (u : Hit r s t x y z w) (a : x ≠ 0)
    (b : slope r ≠ 0) :
    form r s y z w = 0 ∧ recoverX r y z = x ∧ recoverT x y = t := by
  obtain ⟨e,f,g⟩ := u
  have h := (row _ _ _ _ _ e).mp f
  have k := (row _ _ _ _ _ e).mp g
  refine ⟨?_,?_,?_⟩
  · rw [cone,h,k]; ring
  · rw [recoverX,h]; field_simp
  · rw [recoverT,e,energy]; field_simp; ring

theorem toThree (r s y z w : K) (u : form r s y z w = 0)
    (a : recoverX r y z ≠ 0) (b : slope r ≠ 0) :
    Hit r s (recoverT (recoverX r y z) y) (recoverX r y z) y z w := by
  have e := reverse _ y a
  refine ⟨e,(row _ _ _ _ _ e).mpr ?_,(row _ _ _ _ _ e).mpr ?_⟩
  · unfold recoverX; field_simp
  · rw [cone,sub_eq_zero] at u
    unfold recoverX
    field_simp
    linear_combination -u

end HiggsPower
