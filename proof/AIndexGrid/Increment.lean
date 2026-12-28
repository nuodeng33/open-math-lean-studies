module

public import AEndWinding.Seam

@[expose] public section
namespace MultiplicationBudget.AIndexGrid
open unitInterval Set
open MultiplicationBudget.AEndWinding
noncomputable section
variable {p : ℝ} [Fact (0 < p)]

theorem path_lift_exists {x y : AddCircle p} (γ : Path x y) :
    ∃ α : C(I, ℝ), ((↑) : ℝ → AddCircle p) ∘ α = γ := by
  let e : ℝ := (AddCircle.equivIco p 0 x : ℝ)
  have he : (e : AddCircle p) = x := AddCircle.coe_equivIco
  obtain ⟨α,hα,_⟩ := (AddCircle.isCoveringMap_coe p).exists_path_lifts γ.toContinuousMap e
    (γ.source.trans he.symm)
  exact ⟨α,hα⟩

def increment {x y : AddCircle p} (γ : Path x y) : ℝ :=
  ((path_lift_exists γ).choose 1 - (path_lift_exists γ).choose 0)/p

theorem increment_eq {x y : AddCircle p} (γ : Path x y) (α : C(I,ℝ))
    (ha : ((↑) : ℝ → AddCircle p) ∘ α = γ) : increment γ = (α 1-α 0)/p := by
  let β := (path_lift_exists γ).choose
  have hb : ((↑) : ℝ → AddCircle p) ∘ β = γ := (path_lift_exists γ).choose_spec
  let D : I → ℝ := fun t => β t-α t
  have hD : Continuous D := by unfold D; fun_prop
  have hzero (t : I) : (D t : AddCircle p) = 0 := by
    change ((β t - α t : ℝ) : AddCircle p) = 0
    rw [AddCircle.coe_sub]
    have e := congrFun hb t
    have f := congrFun ha t
    change (β t : AddCircle p) = γ t at e
    change (α t : AddCircle p) = γ t at f
    rw [e,f,sub_self]
  have h := (AddCircle.isCoveringMap_coe p).const_of_comp hD
    (fun a b => (hzero a).trans (hzero b).symm) 1 0
  change β 1-α 1 = β 0-α 0 at h
  unfold increment
  change (β 1-β 0)/p = (α 1-α 0)/p
  congr 1
  linarith

theorem loop_increment {x : AddCircle p} (γ : Path x x) :
    increment γ = (loopWinding γ : ℝ) := by
  exact (AddCircle.windingNumber_eq_div γ (path_lift_exists γ).choose
    (path_lift_exists γ).choose_spec).symm

theorem increment_symm {x y : AddCircle p} (γ : Path x y) :
    increment γ.symm = -increment γ := by
  obtain ⟨α,ha⟩ := path_lift_exists γ
  let β : C(I,ℝ) := ⟨fun t => α (σ t), by fun_prop⟩
  have hb : ((↑) : ℝ → AddCircle p) ∘ β = γ.symm := by
    funext t
    exact congrFun ha (σ t)
  rw [increment_eq _ β hb,increment_eq _ α ha]
  change (α (σ 1)-α (σ 0))/p = -((α 1-α 0)/p)
  simp only [symm_one,symm_zero]
  ring
end
end MultiplicationBudget.AIndexGrid
