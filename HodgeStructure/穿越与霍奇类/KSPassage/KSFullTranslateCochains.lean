import KSFullTranslateReindex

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

open KSLane (totalAt productAt)
variable (q : Δ →+ I) (F : Transport M) (A : Weight M)
    (D : V → I → M →+ M)

def labels :=
  ∀ a z i x, F a z (D z i x)=D (shift a z) (i+q a) (F a z x)

omit [Module ℂ M] in
theorem directChain (h : labels q F D) :
    intertwines (direct q F) (direct q F) (fun z => KSLane.total (D z)) := by
  intro a z x
  have t : (direct q F a z).comp (KSLane.total (D z)) =
      (KSLane.total (D (shift a z))).comp (direct q F a z) := by
    apply Finsupp.addHom_ext
    intro i v
    rw [AddMonoidHom.comp_apply,totalAt,mapIn,AddMonoidHom.comp_apply,mapIn,totalAt,h _ _ _ _]
  exact DFunLike.congr_fun t x

omit [Module ℂ M] in
theorem cartesianChain (h : labels q F D) :
    intertwines (cartesian q F) (cartesian q F) (fun z => KSLane.product (D z)) := by
  intro a z x
  apply ext q a
  intro i
  rw [mapOut,productAt,productAt,mapOut,h _ _ _ _]

structure Acts (A : Weight M) (F : Transport M) : Prop where
  data : Action F
  hol : ∀ a, localMap (F a)
  grade : ∀ a z, Hom A A 0 (F a z)

theorem directValid (h : Acts A F) (r : labels q F D) :
    Valid (simple (I →₀ M)) (KSLevel.total (fun _ => A)) (fun z => KSLane.total (D z))
      (direct q F) :=
  ⟨directAction q F h.data,fun a => KSRegular.start (fun i => i+q a)
    (F:=fun _ => F a) (fun _ => h.hol a),fun a z =>
    KSLevel.start (fun i => i+q a) (T:=fun _ => F a z) (fun _ => h.grade a z),
    directChain q F D r⟩

theorem cartesianValid (h : Acts A F) (r : labels q F D) :
    Valid (each I M) (KSLevel.product (fun _ => A)) (fun z => KSLane.product (D z))
      (cartesian q F) :=
  ⟨cartesianAction q F h.data,fun a => KSRegular.finish (fun i => i-q a)
    (F:=fun _ => F a) (fun _ => h.hol a),fun a z =>
    KSLevel.finish (fun i => i-q a) (T:=fun _ => F a z) (fun _ => h.grade a z),
    cartesianChain q F D r⟩

end
end KSTranslate