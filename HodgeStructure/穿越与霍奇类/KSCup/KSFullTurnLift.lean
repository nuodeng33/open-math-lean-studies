import KSFullTurnFrame

namespace KSTurn
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V Sec)
open KSUnary (pair Coef)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

namespace Map
variable {U : KSDeck.System A} {W : KSDeck.System B} (L : Map U W)

def apply : Coef A →+ Coef B where
  toFun X m := ⟨fun z => L.lin ((X m).val z),KSDeck.post (KSDeck.analytic _) _⟩
  map_zero' := funext fun _ => Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := funext fun _ => Subtype.ext (funext fun _ => map_add _ _ _)

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
theorem commutes (r : KSDeck.R) (x : Coef A) : L.apply (r • x) = r • L.apply x :=
  funext fun _ => Subtype.ext (funext fun _ => map_smul L.lin _ _)

def pulls (b : Bool) : KSSingle.Pull (pair U.data b) (pair W.data b) where
  label := AddMonoidHom.id _
  term := L.apply
  agrees a x := funext fun m => Subtype.ext (funext fun z =>
    L.inverse a.2 z ((x (m+a.1)).val (KSDeck.shift a.2 z)))
  l := L.commutes _
  r := L.commutes _

def reverse {b : Bool} {F : V → A} (x : KSArrow.Realization U b F) :
    KSArrow.Realization W b (fun z => L.lin (F z)) :=
  ⟨(L.pulls b).apply x.val,fun m z h => congrArg L.lin (x.property m z h)⟩

theorem survives {b : Bool} {F : V → A} (x : KSArrow.Realization U b F)
    (p : F 0 ≠ 0) : (pair W.data b).nonzero (L.reverse x).val.a :=
  KSArrow.present _ fun h => p (L.faithful (h.trans (map_zero L.lin).symm))

end Map

end
end KSTurn