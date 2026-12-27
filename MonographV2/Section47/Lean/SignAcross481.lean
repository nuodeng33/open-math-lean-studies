import SignCompact481
import Mathlib.Topology.LocallyConstant.Basic

/-! The image of a point generator is constant throughout a connected
subset of one chart away from the closed relative support. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory Set TauCeti
noncomputable section

open Metric Topology Filter
variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem signedPoint_across (D : Set X) (hD : IsClosed D)
    (φ : OpenPartialHomeomorph X SignModel) {S : Set X} (hc : IsPreconnected S)
    (hs : S ⊆ φ.source) (ho : ∀ z ∈ S, z ∉ D)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    extendAt D 25 x (ho x hx) (signedPoint φ x (hs hx)) =
      extendAt D 25 y (ho y hy) (signedPoint φ y (hs hy)) := by
  let f : S → relInt D 25 := fun z =>
    extendAt D 25 z (ho z z.property) (signedPoint φ z (hs z.property))
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro z
    have hz := hs z.property
    have ht := φ.map_source hz
    have hn : φ.target ∩ φ.symm ⁻¹' Dᶜ ∈ 𝓝 (φ z) := by
      have hy' : φ.symm (φ z) ∈ Dᶜ := by
        rw [φ.left_inv hz]
        exact ho _ z.property
      exact inter_mem (φ.open_target.mem_nhds ht)
        ((φ.symm.continuousAt ht).preimage_mem_nhds (hD.isOpen_compl.mem_nhds hy'))
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
    have hj : Continuous (fun v : S => φ v) :=
      continuousOn_iff_continuous_domRestrict.mp (φ.continuousOn.mono hs)
    filter_upwards [hj.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (φ z) hr)]
      with w hw
    exact SignComparison.compact_extend D φ (closedBall (φ z) r) (isCompact_closedBall _ _)
      (convex_closedBall _ _) (fun _ h => (hb h).1) (fun _ h => (hb h).2)
      (hs w.property) hz hw (mem_closedBall_self hr.le) (ho w w.property) (ho z z.property)
  have := Subtype.preconnectedSpace hc
  exact hf.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

#print axioms signedPoint_across
end
end MultiplicationBudget.DropUnion.Twisted481
