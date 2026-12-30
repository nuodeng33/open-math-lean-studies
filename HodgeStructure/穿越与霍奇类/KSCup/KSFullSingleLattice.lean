import KSFullSinglePull

namespace KSSingle
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift)
open KSDeck (Γ Sec V Slot Data input slots)
open KSSeed
open KSLocal (Reflection)
open KSUnary (Arrow Action)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

def project (b : Bool) : Δ →+ Δ where
  toFun a := if b then ((a.1.1,0),a.2) else ((0,a.1.2),a.2)
  map_zero' := by cases b <;> rfl
  map_add' a c := by cases b <;> rfl

def mark (b : Bool) (a : Δ) : Period := if b then a.1.2 else a.1.1

theorem test (b : Bool) (a : Δ) : project b a = a ↔ mark b a = 0 := by
  obtain ⟨⟨x,y⟩,r⟩ := a
  cases b <;> simp [project,mark,eq_comm]

theorem held (b : Bool) (a : Δ) : mark b (project b a) = 0 := by cases b <;> rfl

theorem preserves (b : Bool) (a : Δ) (z : V) :
    KSPlane.shift (project b a) z (KSUnary.first b) = z (KSUnary.first b) ∧
    KSPlane.shift (project b a) z (KSUnary.second b) = z (KSUnary.second b) := by
  cases b <;> simp [KSPlane.shift,KSPlane.offset,KSPatch.unpack,KSOuter.embed,
    KSPlane.labels,KSUnary.first,KSUnary.second,project,displacement]

variable (b : Bool) {U : KSDeck.System A} (T : Lift U)

def action : Action (Sec A) where
  move a := {
    toFun s := ⟨fun z => (T.U (project b a) z).symm (s.val (KSPlane.shift (project b a) z)),
       KSDeck.variableApply (fun z => (T.U (project b a) z).symm.toLinearMap)
         (T.inverseVaries _) (KSDeck.pre (KSDeck.analytic s) (KSPlane.shiftAnalytic _))⟩
    map_zero' := Subtype.ext (funext fun _ => map_zero _)
    map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _) }
  identity s := by
    apply Subtype.ext
    funext z
    change (T.U (project b 0) z).symm (s.val (KSPlane.shift (project b 0) z)) = _
    rw [map_zero,KSPlane.shiftZero]
    apply (T.U 0 z).injective
    rw [LinearEquiv.apply_symm_apply,T.unit]
  together a c s := by
    apply Subtype.ext
    funext z
    change (T.U (project b a) z).symm ((T.U (project b c) (KSPlane.shift (project b a) z)).symm
      (s.val (KSPlane.shift (project b c) (KSPlane.shift (project b a) z)))) =
      (T.U (project b (a+c)) z).symm (s.val (KSPlane.shift (project b (a+c)) z))
    rw [T.inverseComp,map_add,KSPlane.shiftPlus]

theorem atInput (a : Δ) (s : Sec A) (z : V) :
    ((action b T).move a s).val z =
      (T.U (project b a) z).symm (s.val (KSPlane.shift (project b a) z)) := rfl

end
end KSSingle