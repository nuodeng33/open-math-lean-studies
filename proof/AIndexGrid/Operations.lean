module

public import AIndexGrid.Increment

@[expose] public section
namespace MultiplicationBudget.AIndexGrid
open unitInterval Set
open MultiplicationBudget.AEndWinding
noncomputable section
variable {p : ℝ} [Fact (0 < p)]

theorem increment_trans {x y z : AddCircle p} (γ : Path x y) (δ : Path y z) :
    increment (γ.trans δ) = increment γ + increment δ := by
  obtain ⟨α,ha⟩ := path_lift_exists γ
  obtain ⟨β,hb⟩ := path_lift_exists δ
  have ha' (t : I) : (α t : AddCircle p) = γ t := congrFun ha t
  have hb' (t : I) : (β t : AddCircle p) = δ t := congrFun hb t
  have hshift : ((α 1-β 0 : ℝ) : AddCircle p) = 0 := by
    rw [AddCircle.coe_sub,ha',hb',γ.target,δ.source,sub_self]
  let β' : C(I,ℝ) := ⟨fun t => β t+(α 1-β 0),by fun_prop⟩
  have hβ0 : β' 0 = α 1 := by change β 0+(α 1-β 0) = α 1; ring
  have hb'' (t : I) : (β' t : AddCircle p) = δ t := by
    change ((β t+(α 1-β 0) : ℝ) : AddCircle p) = δ t
    rw [AddCircle.coe_add,hb',hshift,add_zero]
  let a : Path (α 0) (α 1) := ⟨α,rfl,rfl⟩
  let b : Path (α 1) (β' 1) := ⟨β',hβ0,rfl⟩
  have h : ((↑) : ℝ → AddCircle p) ∘ (a.trans b).toContinuousMap = γ.trans δ := by
    funext t
    change ((a.trans b) t : AddCircle p) = (γ.trans δ) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact ha' _
    · exact hb'' _
  rw [increment_eq _ _ h,increment_eq _ α ha,increment_eq _ β hb]
  change ((a.trans b) 1-(a.trans b) 0)/p = (α 1-α 0)/p+(β 1-β 0)/p
  rw [Path.target,Path.source]
  change (β 1+(α 1-β 0)-α 0)/p = _
  ring

def addLoops {x y : AddCircle p} (γ : Path x x) (δ : Path y y) : Path (x+y) (x+y) where
  toFun t := γ t + δ t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem winding_addLoops {x y : AddCircle p} (γ : Path x x) (δ : Path y y) :
    loopWinding (addLoops γ δ) = loopWinding γ + loopWinding δ := by
  obtain ⟨α,ha⟩ := path_lift_exists γ
  obtain ⟨β,hb⟩ := path_lift_exists δ
  let c : C(I,ℝ) := ⟨fun t => α t+β t,by fun_prop⟩
  have hc : ((↑) : ℝ → AddCircle p) ∘ c = addLoops γ δ := by
    funext t
    change ((α t+β t : ℝ) : AddCircle p) = γ t+δ t
    rw [AddCircle.coe_add,show (α t : AddCircle p)=γ t from congrFun ha t,
      show (β t : AddCircle p)=δ t from congrFun hb t]
  have he : increment (addLoops γ δ) = increment γ + increment δ := by
    rw [increment_eq _ c hc,increment_eq _ α ha,increment_eq _ β hb]
    change (α 1+β 1-(α 0+β 0))/p = (α 1-α 0)/p+(β 1-β 0)/p
    ring
  rw [loop_increment,loop_increment,loop_increment] at he
  exact_mod_cast he
end
end MultiplicationBudget.AIndexGrid
