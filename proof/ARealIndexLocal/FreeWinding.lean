module

public import AEndWinding.Seam

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open unitInterval Set Filter Topology
open MultiplicationBudget.AEndWinding
noncomputable section
variable {p : ℝ} [Fact (0 < p)]

def loopSlice (H : C(I × I, AddCircle p)) (hc : ∀ s : I, H (s,1)=H (s,0)) (s : I) :
    Path (H (s,0)) (H (s,0)) where
  toFun t := H (s,t)
  continuous_toFun := H.continuous.comp (by fun_prop)
  source' := rfl
  target' := hc s

theorem free_loop_winding (H : C(I × I, AddCircle p)) (hc : ∀ s : I, H (s,1)=H (s,0))
    (s t : I) :
    loopWinding (loopSlice H hc s)=loopWinding (loopSlice H hc t) := by
  let cov := AddCircle.isCoveringMap_coe p
  obtain ⟨α,hα⟩ := lift_exists (loopSlice H hc 0)
  have h0 : ∀ a : I, H (0,a) = (α a : AddCircle p) := by
    intro a
    exact (congrFun hα a).symm
  let L := cov.liftHomotopy H α h0
  have hL : ∀ s a : I, (L (s,a) : AddCircle p)=H (s,a) :=
    fun s a => congrFun (cov.liftHomotopy_lifts H α h0) (s,a)
  let Δ : I → ℝ := fun s => L (s,1)-L (s,0)
  have hΔ : Continuous Δ := by unfold Δ; fun_prop
  have hzero (u : I) : (Δ u : AddCircle p)=0 := by
    change ((L (u,1)-L (u,0) : ℝ) : AddCircle p)=0
    rw [AddCircle.coe_sub,hL,hL,hc,sub_self]
  have heq : Δ s=Δ t := cov.const_of_comp hΔ (fun a b => (hzero a).trans (hzero b).symm) s t
  let Ls : C(I,ℝ) := ⟨fun a => L (s,a),by fun_prop⟩
  let Lt : C(I,ℝ) := ⟨fun a => L (t,a),by fun_prop⟩
  have hs : ((↑) : ℝ → AddCircle p) ∘ Ls = loopSlice H hc s :=
    funext fun a => hL s a
  have ht : ((↑) : ℝ → AddCircle p) ∘ Lt = loopSlice H hc t :=
    funext fun a => hL t a
  have hs' := AddCircle.windingNumber_eq_div (loopSlice H hc s) Ls hs
  have ht' := AddCircle.windingNumber_eq_div (loopSlice H hc t) Lt ht
  change (loopWinding (loopSlice H hc s) : ℝ)=Δ s/p at hs'
  change (loopWinding (loopSlice H hc t) : ℝ)=Δ t/p at ht'
  have hfinal : (loopWinding (loopSlice H hc s) : ℝ) = (loopWinding (loopSlice H hc t) : ℝ) :=
    hs'.trans (by rw [heq,← ht'])
  exact_mod_cast hfinal
end
end MultiplicationBudget.ARealIndexLocal
