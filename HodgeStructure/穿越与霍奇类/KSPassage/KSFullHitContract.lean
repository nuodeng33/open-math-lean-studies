import KSFullHitDetection

namespace KSHit
open KSKoszul KSSlot
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLevel (Weight Hom)
variable {M N P Q : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
  [AddCommGroup P] [AddCommGroup Q] {I J : Type}
variable {A : Weight M} {D : M →+ M} {E : N →+ N} {F : M →+ N}

open KSBar (augmentation unit)
variable (S : KSBar.Complex M) (T : KSBar.Complex N)
    (f : KSBar.Group M →+ KSBar.Group N)

def shadow : M →+ N := augmentation.comp (f.comp unit)

def filling : KSBar.Group M →+ KSBar.Group N :=
  T.cone.comp f + unit.comp (augmentation.comp (f.comp S.cone))

omit [Module ℂ M] in
theorem erased (d : T.d=0) (a : ∀ x, T.D (f x) = f (S.D x))
    (h : ∀ x, shadow f x=0) (x : KSBar.Group M) :
    augmentation (f (S.cone (S.D x))) = augmentation (f x) := by
  have y := congrArg (fun w => augmentation (f w)) (S.contraction x)
  change augmentation (f (S.D (S.cone x)+S.cone (S.D x))) =
    augmentation (f (x-unit (augmentation x))) at y
  rw [map_add,map_add,←a,T.commute,d,AddMonoidHom.zero_apply,zero_add,
    map_sub,map_sub,show augmentation (f (unit (augmentation x)))=0 from h _,sub_zero] at y
  exact y

omit [Module ℂ M] in
theorem shrinks (d : T.d=0) (a : ∀ x, T.D (f x) = f (S.D x))
    (h : ∀ x, shadow f x=0) : KSModel.null S T f := by
  refine ⟨filling S T f,fun x => ?_⟩
  change f x = T.D (T.cone (f x) + unit (augmentation (f (S.cone x)))) +
    (T.cone (f (S.D x)) + unit (augmentation (f (S.cone (S.D x)))))
  rw [erased S T f d a h,map_add,T.sectionMap,d,AddMonoidHom.zero_apply,
    map_zero,add_zero,←a,←add_assoc,T.contraction,sub_add_cancel]

theorem nonzero (u : spans A) (c : S.d=0) (d : T.d=0)
    (a : ∀ x, T.D (f x) = f (S.D x)) (p : ¬KSModel.null S T f) :
    sees (KSWeighted.group A) S.D T.D f := by
  have r : ∃ i, ∃ x ∈ A i, shadow f x≠0 := by
    by_contra! v
    exact p (shrinks S T f d a (u _ v))
  obtain ⟨i,x,v,q⟩ := r
  have w := (KSWeighted.unit A).degree i x v
  rw [add_zero] at w
  refine ⟨i,unit x,w,?_,?_⟩
  · rw [S.sectionMap,c,AddMonoidHom.zero_apply,map_zero]
  rintro ⟨y,e⟩
  apply q
  change augmentation (f (unit x))=0
  rw [←e,T.commute,d,AddMonoidHom.zero_apply]

end
end KSHit