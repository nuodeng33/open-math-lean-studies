import Centers481
import Layer481

/-! Relative top cells have open coordinate charts in their own layer. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

namespace Centers481
variable {r : Mark481 V} {k : ℕ} {T : Set Plane} (C : Centers481 r k T)

include C in
theorem charts (x : ↥(level481 r (k+1))) (hx : x.val ∈ T) :
    ∃ e : OpenPartialHomeomorph ↥(level481 r (k+1)) (Fin k → ℝ), x ∈ e.source := by
  let s := footprint481 r x.val
  let a := coord481 s k (C.1 _ hx).2
  let U : Set ↥(level481 r (k+1)) := {b | s ⊆ footprint481 r b.val}
  have op : IsOpen U := by
    have g (i : V) : Continuous (fun b : ↥(level481 r (k+1)) => bary481 r b.val i) :=
      (continuous_apply i).comp ((continuous_bary481 r).comp continuous_subtypeVal)
    have eq : U = ⋂ i : ↥s, {b : ↥(level481 r (k+1)) | 0 < bary481 r b.val i.val} := by
      ext b
      rw [mem_iInter]
      exact ⟨fun h i => mem_face481.mp (h i.property),
        fun h i hi => mem_face481.mpr (h ⟨i,hi⟩)⟩
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (g i.val)
  have inside (z : patch481 k) : a.fill z.val ∈ body481 r false :=
    same_body481 r (bary_body481 r x.val) (a.filled z.property).1 (a.filled z.property).2
  let lift : patch481 k → body481 r false := fun z => ⟨_,inside z⟩
  have shape (z : patch481 k) : footprint481 r (planeOf481 r (lift z)) = s := by
    rw [footprint481,bary_planeOf481]
    exact (a.filled z.property).2
  have active (z : patch481 k) : planeOf481 r (lift z) ∈ level481 r (k+1) :=
    Or.inr (by rw [shape]; exact (C.1 _ hx).2.le)
  let g : patch481 k → ↥(level481 r (k+1)) := fun z => ⟨_,active z⟩
  have cg : Continuous g := by
    have cl : Continuous lift := (a.continuous_fill.comp continuous_subtypeVal).subtype_mk _
    exact ((continuous_planeOf481 r).comp cl).subtype_mk _
  let back : (Fin k → ℝ) → ↥(level481 r (k+1)) := fun z => if h : z ∈ patch481 k then g ⟨z,h⟩ else x
  have back_eq (z : Fin k → ℝ) (hz : z ∈ patch481 k) : back z = g ⟨z,hz⟩ := by
    simp [back,hz]
  let f : ↥(level481 r (k+1)) → (Fin k → ℝ) := fun b => a.take (bary481 r b.val)
  have law (b : ↥(level481 r (k+1))) (hb : b ∈ U) : f b ∈ patch481 k ∧ a.fill (f b) = bary481 r b.val :=
    a.took (bary_simplex481 r b.val) (C.contains hx b.property hb).2.symm

  refine ⟨{ toFun := f
            invFun := back
            source := U
            target := patch481 k
            map_source' := fun b hb => (law b hb).1
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_
            open_source := op
            open_target := open_patch481 k },?_⟩
  · intro z hz
    rw [back_eq z hz]
    exact le_of_eq (shape ⟨z,hz⟩).symm
  · intro b hb
    rw [back_eq _ (law b hb).1]
    apply Subtype.ext
    apply bary_injective481 r
    exact (bary_planeOf481 r (lift ⟨f b,(law b hb).1⟩)).trans (law b hb).2
  · intro z hz
    rw [back_eq _ hz]
    change a.take (bary481 r (planeOf481 r (lift ⟨z,hz⟩))) = z
    rw [bary_planeOf481]
    exact a.take_fill z
  · exact (a.take.continuous_of_finiteDimensional.comp
      ((continuous_bary481 r).comp continuous_subtypeVal)).continuousOn
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (show (patch481 k).domRestrict back = g from
      funext fun z => back_eq z.val z.property).symm ▸ cg
  exact Finset.Subset.refl _

#print axioms charts
end Centers481
end
end MultiplicationBudget.DropUnion.Twisted481
