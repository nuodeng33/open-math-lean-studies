import KSFullBarTotal

namespace KSBar
open KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

namespace Complex
variable (A : Complex M)

theorem commute (x : Group M) : augmentation (A.D x) = A.d (augmentation x) := by
  have z (x : Group M) : augmentation (boundary x) = 0 :=
    DFunLike.congr_fun erase x
  have h : augmentation.comp (over A.d) = A.d.comp augmentation := by
    apply determine
    intro n w t
    rw [AddMonoidHom.comp_apply,overAt,augment,AddMonoidHom.comp_apply,augment]
    split
    · rfl
    exact (map_zero _).symm
  rw [D,AddMonoidHom.add_apply,map_add,AddMonoidHom.comp_apply,z,add_zero]
  exact DFunLike.congr_fun h x

theorem sectionMap (x : M) : A.D (unit x) = unit (A.d x) := by
  rw [D,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,unit,overAt,overAt,boundaryZero,add_zero]

theorem comparison (x : Group M) (h : A.D x = 0) :
    (∃ y, A.D y = x) ↔ ∃ z, A.d z = augmentation x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨augmentation y,(A.commute _).symm⟩
  rintro ⟨z,r⟩
  have g := A.contraction x
  rw [h,map_zero,add_zero] at g
  exact ⟨A.cone x + unit z,by rw [map_add,g,A.sectionMap,r,sub_add_cancel]⟩

theorem lifts (z : M) (h : A.d z = 0) :
    ∃ x, A.D x = 0 ∧ augmentation x=z :=
  ⟨unit z,by rw [A.sectionMap,h,map_zero],round _⟩

end Complex

end
end KSBar