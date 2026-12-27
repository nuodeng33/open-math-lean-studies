import Layer481
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.Set.Finite.Lattice

/-! Strong collapses and finite systems of punctured charts lift to a finite cover. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set
noncomputable section
variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

def collapse_upstairs (hp : IsCoveringMap p) {U A : Set X} (K : Collapse481 U A) :
    Collapse481 (p ⁻¹' U) (p ⁻¹' A) := by
  let q : C(↥(p ⁻¹' U), ↥U) :=
    ⟨U.restrictPreimage p, hp.continuous.restrictPreimage⟩
  let r : C(unitInterval × ↥(p ⁻¹' U), unitInterval × ↥U) :=
    ⟨fun z => (z.1, q z.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  let H := K.H.comp r
  let f := ContinuousMap.subtypeVal (p ⁻¹' U)
  have h0 (z : ↥(p ⁻¹' U)) : H (0,z) = p (f z) := K.start (q z)
  let L := hp.liftHomotopy H f h0
  have hL (t : unitInterval) (z : ↥(p ⁻¹' U)) :
      p (L (t,z)) = K.H (t, q z) := congrFun (hp.liftHomotopy_lifts H f h0) (t,z)
  refine ⟨L, ?_, hp.liftHomotopy_zero H f h0, ?_, ?_⟩
  · intro t z
    change p (L (t,z)) ∈ U
    rw [hL]
    exact K.stay _ _
  · intro z
    change p (L (1,z)) ∈ A
    rw [hL]
    exact K.finish (q z)
  · intro t z hz
    have hc : Continuous fun s : unitInterval => L (s,z) :=
      L.continuous.comp (continuous_id.prodMk continuous_const)
    have he (a b : unitInterval) : p (L (a,z)) = p (L (b,z)) := by
      rw [hL, hL, K.fixed a (q z) hz, K.fixed b (q z) hz]
    exact (hp.const_of_comp hc he t 0).trans (hp.liftHomotopy_zero H f h0 z)

theorem layer_upstairs (hp : IsCoveringMap p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    {k : ℕ} {A B T : Set X} (h : Layer481 k A B T) :
    Layer481 k (p ⁻¹' A) (p ⁻¹' B) (p ⁻¹' T) := by
  refine ⟨h.finite.preimage' (fun x _ => hf x), ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact h.below hx
  · exact fun _ hx => h.points hx
  · intro x hx
    obtain ⟨e, he⟩ := h.charts ⟨p x.val, x.property⟩ hx
    obtain ⟨f, hxf, hfe⟩ := (hp.restrictPreimage B).isLocalHomeomorph x
    refine ⟨f.trans e, hxf, ?_⟩
    change f x ∈ e.source
    rw [← hfe]
    exact he
  · exact ⟨collapse_upstairs hp (Classical.choice h.collapse)⟩

theorem filtration_upstairs (hp : IsCoveringMap p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    {D : Set X} {n : ℕ} {Y T : ℕ → Set X} (h : Filtration481 D n Y T) :
    Filtration481 (p ⁻¹' D) n (fun k => p ⁻¹' Y k) (fun k => p ⁻¹' T k) where
  bottom := by rw [h.bottom]
  top := by rw [h.top, preimage_univ]
  step := fun k hk => layer_upstairs hp hf (h.step k hk)

#print axioms collapse_upstairs
#print axioms layer_upstairs
#print axioms filtration_upstairs
end
end MultiplicationBudget.DropUnion.Twisted481
