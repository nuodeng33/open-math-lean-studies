import KSFullTranslateLaw

namespace KSTranslate
open KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Δ shift)
open KSLevel (Weight Hom)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {I : Type} [AddCommGroup I]

open KSLane (start endAt startAt endValue total product)
variable (q : Δ →+ I) (F : Transport M)

def direct : Transport (I →₀ M) :=
  fun a z => KSLane.start (fun i => i+q a) (fun _ => F a z)
def cartesian : Transport (I → M) :=
  fun a z => endAt (fun i => i-q a) (fun _ => F a z)

omit [Module ℂ M] in
theorem mapIn (a : Δ) (z : V) (i : I) (x : M) :
    direct q F a z (Finsupp.single i x) = Finsupp.single (i+q a) (F a z x) :=
  startAt _ _ _ _

omit [Module ℂ M] in
theorem mapOut (a : Δ) (z : V) (i : I) (x : I → M) :
    cartesian q F a z x (i+q a) = F a z (x i) := by
  rw [cartesian,endValue,add_sub_cancel_right]

omit [Module ℂ M] [AddCommGroup M] in
theorem ext (a : Δ) {x y : I → M} (h : ∀ i, x (i+q a)=y (i+q a)) : x=y := by
  funext i
  simpa only [sub_add_cancel] using h (i-q a)

omit [Module ℂ M] in
theorem directAction (h : Action F) : Action (direct q F) := by
  constructor
  · intro z x
    have p : direct q F 0 z = AddMonoidHom.id _ := by
      apply Finsupp.addHom_ext
      intro i y
      rw [mapIn,h.start,map_zero,add_zero]
      rfl
    rw [p]
    rfl
  intro a b z x
  have p : direct q F (a+b) z = (direct q F b (shift a z)).comp (direct q F a z) := by
    apply Finsupp.addHom_ext
    intro i y
    rw [AddMonoidHom.comp_apply,mapIn,mapIn,mapIn,h.comp,map_add,add_assoc]
  exact DFunLike.congr_fun p x

omit [Module ℂ M] in
theorem cartesianAction (h : Action F) : Action (cartesian q F) := by
  constructor
  · intro z x
    apply ext q 0
    intro i
    rw [mapOut,map_zero,add_zero,h.start]
  intro a b z x
  apply ext q (a+b)
  intro i
  rw [mapOut,map_add,←add_assoc,mapOut,mapOut,h.comp]

end
end KSTranslate