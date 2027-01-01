import TwinCurveJoint

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [CharZero K]

theorem extraction {A : Module.End K V} {t y : K} (ha : ReducedAt A t)
    (hc : y^2 = t^3+t) (hy : y ≠ 0) (n : ℕ) :
    Nonempty (joint (doubleMap A) (lift A) t y (n+1) ≃ₗ[K] LinearMap.ker (shift A t)) := ⟨{

  toFun p := ⟨p.val.2, (ker_iff ..).mpr ((joint_formula ha hc hy n p.val).mp p.property).1⟩
  invFun v := ⟨(y • v.val,v.val), (joint_formula ha hc hy n _).mpr
    ⟨(ker_iff ..).mp v.property,rfl⟩⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext ((joint_formula ha hc hy n _).mp p.property).2.symm rfl
  right_inv v := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }⟩

theorem same_dimension {A : Module.End K V} {t y : K} (ha : ReducedAt A t)
    (hc : y^2 = t^3+t) (hy : y ≠ 0) (n : ℕ) :
    Module.finrank K (joint (doubleMap A) (lift A) t y (n+1)) =
    Module.finrank K (LinearMap.ker (shift A t)) := by
  obtain ⟨e⟩ := extraction ha hc hy n
  exact e.finrank_eq

end TwinCurve
