module

public import StructureCompetition.Intrinsic.HeightPresentation
public import StructureCompetition.Intrinsic.FiberHomotopy
public import StructureCompetition.Intrinsic.MaximalHeight

/-! The unconditional height presentation and the exact additional lifting condition for the stable core. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Type} [TopologicalSpace P] {e : P → E} {M : Set P}

theorem proper_model (he : IsEmbedding e)
    (hd : Semi (fun x => x ∈ Set.range e)) (hm : Semi (fun x => x ∈ e '' M)) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι), c.domain = M ∧
      ∀ k : ℕ, 0 < k →
        IsClosed (c.space k) ∧ Presents e (c.project k) ∧ IsProperMap (c.project k) ∧
        c.project k '' c.positive k = M ∧ IsOpen (c.positive k) ∧
        Continuous (c.base k) ∧ c.project k ∘ c.base k = id ∧
        (∀ x, ∃ a ∈ Icc (0:ℝ) 1, c.height k '' ((c.project k) ⁻¹' {x}) = Icc 0 a) ∧
        Nonempty ((ContinuousMap.id (c.space k)).HomotopyWith (c.retract k)
          (fun f => (∀ z, c.project k (f z) = c.project k z) ∧
            ∀ x, f (c.base k x) = c.base k x)) := by
  obtain ⟨ι,_,r,hr,eq⟩ := height_presentation hm
  let c := restrict r he.continuous
  have ec : c.domain = M := restrict_domain he eq
  refine ⟨ι,inferInstance,c,ec,fun k hk => ⟨c.closed k,proper_presents he hd hr k,
    c.proper k,(c.positive_image k hk).trans ec,c.positive_open k,c.continuous_base k,
    c.section_id k,fun x => ?_,⟨c.fiberwise k⟩⟩⟩
  rw [c.project_fiber]
  exact c.vertical_interval k x

theorem proper_core_model {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {f : P → Y} (he : IsEmbedding e)
    (hf : Semi (fun x => x ∈ Diagram e f)) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule P ι), c.domain = stableCore f ∧
      ∀ k : ℕ, 0 < k → Presents e (c.project k) ∧ IsProperMap (c.project k) ∧
        c.project k '' c.positive k = stableCore f ∧
        (c.Lifts k f (closure (range f)) →
          robustLocus (f ∘ c.project k) = c.positive k ∪ c.base k '' robustLocus f ∧
          c.project k '' robustLocus (f ∘ c.project k) = stableCore f ∧
          stableCore (f ∘ c.project k) = c.project k ⁻¹' stableCore f) := by
  obtain ⟨ι,_,c,ec,good⟩ := proper_model he (semi_parameter hf) (stable_semi he hf)
  refine ⟨ι,inferInstance,c,ec,fun k hk => ?_⟩
  obtain ⟨_,pres,proper,img,_⟩ := good k hk
  exact ⟨pres,proper,img,fun h => ⟨c.robust_eq k h,c.robust_image k hk h ec,c.core_eq k h ec⟩⟩

end
end StructureCompetition.Intrinsic
