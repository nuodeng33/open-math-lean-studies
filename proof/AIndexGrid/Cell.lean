module

public import AIndexGrid.Operations

@[expose] public section
namespace MultiplicationBudget.AIndexGrid
open unitInterval Set
noncomputable section
variable {p : ℝ} [Fact (0 < p)]
def horizontal (H : C(I × I, AddCircle p)) (y : I) : Path (H (0,y)) (H (1,y)) where
  toFun x := H (x,y)
  continuous_toFun := H.continuous.comp (by fun_prop)
  source' := rfl
  target' := rfl

def vertical (H : C(I × I, AddCircle p)) (x : I) : Path (H (x,0)) (H (x,1)) where
  toFun y := H (x,y)
  continuous_toFun := H.continuous.comp (by fun_prop)
  source' := rfl
  target' := rfl

theorem cell_balance (H : C(I × I,AddCircle p)) :
    increment (horizontal H 0) + increment (vertical H 1) -
      increment (horizontal H 1) - increment (vertical H 0) = 0 := by
  obtain ⟨α,ha⟩ := path_lift_exists (vertical H 0)
  have h0 (a : I) : H (0,a) = (α a : AddCircle p) := (congrFun ha a).symm
  let cov := AddCircle.isCoveringMap_coe p
  let L := cov.liftHomotopy H α h0
  have hL (s a : I) : (L (s,a) : AddCircle p) = H (s,a) :=
    congrFun (cov.liftHomotopy_lifts H α h0) (s,a)
  let lx (y : I) : C(I,ℝ) := ⟨fun x => L (x,y),by fun_prop⟩
  let ly (x : I) : C(I,ℝ) := ⟨fun y => L (x,y),by fun_prop⟩
  have hx (y : I) : increment (horizontal H y) = (L (1,y)-L (0,y))/p :=
    increment_eq _ (lx y) (funext fun x => hL x y)
  have hy (x : I) : increment (vertical H x) = (L (x,1)-L (x,0))/p :=
    increment_eq _ (ly x) (funext fun y => hL x y)
  rw [hx,hy,hx,hy]
  ring
end
end MultiplicationBudget.AIndexGrid
