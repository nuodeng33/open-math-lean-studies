import KSFullCovLeave

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

variable {T I R : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I] [CommRing R]
   (L : Reflection T I R) (G : T → Change I R) (v : KSLocal.Chart T)

def middle (i j : Bool) : Module.End R (PairBox I R) ≃ₗ[R] Module.End R (PairBox I R) :=
  LinearEquiv.arrowCongr (entry G v i) (exit G v j)

def target (p : Bool) : (FourBox I R →ₗ[R] R) ≃ₗ[R] (FourBox I R →ₗ[R] R) :=
  LinearEquiv.arrowCongr (full G v p) (LinearEquiv.refl R R)

theorem via (p i j : Bool) (h : v.meets (Reflection.which i j)) :
    middle G v i j (L.via v p i j) = (replace L G).via v p i j := by
  obtain ⟨a,b⟩ := atMeeting v i j h
  apply LinearMap.ext
  intro X
  rw [middle,LinearEquiv.arrowCongr_apply,Reflection.via,LinearMap.comp_apply,leaves L G v p j b,
      enters L G v p i a,LinearEquiv.apply_symm_apply]
  rfl

theorem source (p i : Bool) (h : v.meets 4) :
    full G v p (L.source v p i) = (replace L G).source v p i := by
  have b : v.h (first i) = 0 := by cases i;exact h.1;exact h.2
  rw [Reflection.source,Reflection.source,enters L G v p i b,starts L G v h i]

theorem out (p i : Bool) (h : v.meets 5) :
    target G v p (L.target v p i) = (replace L G).target v p i := by
  have b : v.h (lastAt i) = 0 := by cases i;exact h.1;exact h.2
  apply LinearMap.ext
  intro X
  rw [target,LinearEquiv.arrowCongr_apply,LinearEquiv.refl_apply,
     Reflection.target,LinearMap.comp_apply,←ends G v h i,leaves L G v p i b,
     LinearEquiv.apply_symm_apply]
  rfl

end
end KSCov