import KSFullCovComposite

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

variable {U R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (G : U → M ≃ₗ[R] M)

def arrow (u v : U) := (G u).symm.trans (G v)

theorem arrowSelf (u : U) (x : M) : arrow G u u x = x :=
  (G u).apply_symm_apply x

theorem arrowComp (u v w : U) (x : M) :
    arrow G v w (arrow G u v x) = arrow G u w x := by simp [arrow]

theorem arrowFrame (u v : U) (x : M) : arrow G u v (G u x) = G v x := by simp [arrow]

def onBoth (A : M ≃ₗ[R] M) (x : Both M) : Both M := fun i j => A (x i j)

theorem vertical (A : M ≃ₗ[R] M) (f g : R × R) (x : Both M) :
    product f g (onBoth A x) = onBoth A (product f g x) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [product,D,onBoth,Matrix.vecHead,Matrix.vecTail]

theorem preserves (A : M ≃ₗ[R] M) (n : ℕ) (x : Both M) (h : Pure n x) :
    Pure n (onBoth A x) := by
  funext i j
  rw [part]
  split
  · rfl
  rename_i p
  rw [onBoth,h.vanish p,map_zero]

theorem codim (A : M ≃ₗ[R] M) (f g : R × R) (x : M) :
    combined f g (A x) ↔ combined f g x := by
  constructor
  · intro h
    simpa using combinedMap A.symm.toLinearMap h
  exact combinedMap A.toLinearMap

theorem moveZero (u v : U) (x y a : M)
    {f g : R × R} (e : combined f g (x-G u a)) (h : combined f g (y-G v a)) :
    combined f g (arrow G u v x - y) := by
  have q := (codim (arrow G u v) _ _ _).mpr e
  rw [map_sub,arrowFrame] at q
  simpa only [sub_sub_sub_cancel_right] using combinedSub q h

end
end KSCov