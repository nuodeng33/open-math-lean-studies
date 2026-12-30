import KSFullFiveOdd

namespace KSFive
open KSLane KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem startPass (f : Bool → A →+ B) (g : Bool → Bool → B →+ C) :
    (table g).comp (pair (f false) (-(f true))) =
      pair ((g false false).comp (f false) - (g false true).comp (f true))
        ((g true false).comp (f false) - (g true true).comp (f true)) := by
  apply AddMonoidHom.ext
  intro x
  funext i
  cases i <;> rw [AddMonoidHom.comp_apply,tableAt,left,right,AddMonoidHom.neg_apply,map_neg,
    ←sub_eq_add_neg] <;> rfl

theorem endPass (f : Bool → Bool → A →+ B) (g : Bool → B →+ C) :
    (line (g false) (-(g true))).comp (table f) =
      line ((g false).comp (f false false)-(g true).comp (f true false))
        ((g false).comp (f false true)-(g true).comp (f true true)) := by
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.comp_apply,lineAt,lineAt,tableAt,tableAt]
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.neg_apply,
    AddMonoidHom.sub_apply,map_add]
  abel

theorem middlePass (f : Bool → Bool → A →+ B) (g : Bool → Bool → B →+ C) (b : Bool) :
    ((table g).comp (sign (!b))).comp ((sign b).comp (table f)) =
      table (fun j i =>
        (g j false).comp (f false i) - (g j true).comp (f true i)) := by
  apply AddMonoidHom.ext
  intro x
  funext i
  simp only [AddMonoidHom.comp_apply,twice]
  rw [tableAt,tableAt]
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply]
  change g i false (f false false (x false) + f false true (x true)) +
      g i true (-(f true false (x false) + f true true (x true))) =
    (g i false (f false false (x false)) - g i true (f true false (x false))) +
      (g i false (f false true (x true)) - g i true (f true true (x true)))
  rw [map_neg,map_add,map_add]
  abel

end
end KSFive