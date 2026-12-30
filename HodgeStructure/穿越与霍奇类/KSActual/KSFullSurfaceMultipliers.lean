import KSFullSurfaceSigns

namespace KSSurface
open Filter Topology KSRegular KSPin KSLocale KSStratum KSNative
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (labels both)
open scoped Classical
variable {J M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {p : V} {i : ℤ} {A : Weight M} {D : V → J → M →+ M}
open KSPlane (Δ shift)
open KSTranslate (Transport)
variable {s : Slice J M W} {F : Transport M} {G : Transport W}

open KSTranslate (direct cartesian mapIn mapOut)
variable [AddCommGroup J] {d : Δ → J}

omit [Module ℂ M] in
theorem remap (c : Δ →+ J) (F : Transport M) (a : Δ) (z : V) (x : J →₀ M) (j : J) :
    direct c F a z x (j+c a)=F a z (x j) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y h t => simp only [map_add,add_apply,h,t]
  | single l x =>
    rw [mapIn]
    by_cases h : j=l
    · subst l; rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne (show j+c a≠l+c a from fun w => h (add_right_cancel w)),
      Finsupp.single_eq_of_ne h,map_zero]

theorem equivIn {B : Transport (J →₀ M)} (m : moves s d) (h : slotCompat s F G)
    (b : ∀ a z x j, B a z x (j+d a)=F a z (x j))
    (a : Δ) (z : V) (x : J →₀ M) :
    readIn s (shift a z) (B a z x)=G a z (readIn s z x) := by
  by_cases c : z ∈ actual s
  · obtain ⟨j,v⟩ := c
    rw [inAt s _ ((m a z j).mpr v),b,h,inAt s z v]
  rw [(outside s _ (absent m a z c)).2,(outside s z c).2,LinearMap.zero_apply,
    LinearMap.zero_apply,map_zero]

theorem equivOut {B : Transport (J → M)} (m : moves s d) (h : slotCompat s F G)
    (b : ∀ a z x j, B a z x (j+d a)=F a z (x j))
    (a : Δ) (z : V) (x : J → M) :
    readOut s (shift a z) (B a z x)=G a z (readOut s z x) := by
  by_cases c : z ∈ actual s
  · obtain ⟨j,v⟩ := c
    rw [outAt s _ ((m a z j).mpr v),b,h,outAt s z v]
  rw [(outside s _ (absent m a z c)).1,(outside s z c).1,LinearMap.zero_apply,
    LinearMap.zero_apply,map_zero]

end
end KSSurface