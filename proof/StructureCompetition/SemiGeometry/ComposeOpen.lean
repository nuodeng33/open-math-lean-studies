module

public import StructureCompetition.SemiGeometry.Components

/-! Relative openness of the projection is preserved under a second projection. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def intersectBase (R : Set ((X × Y) × ℝ)) (A : Set (X × Y)) :=
  {z : X × Y × ℝ | (z.1,z.2.1) ∈ A ∧ ((z.1,z.2.1),z.2.2) ∈ R}

theorem open_trans {R : Set ((X × Y) × ℝ)} {A : Set (X × Y)}
    (ho : OpenFibers R) (hp : OpenFibers A) (ha : A ⊆ Prod.fst '' R) :
    OpenFibers (intersectBase R A) := by
  rintro x ⟨u,v⟩ ⟨hu,hv⟩ V hV
  obtain ⟨U,hU,W,hW,hh⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨M,hM,N,hN,hm⟩ := mem_nhds_prod_iff.mp (ho (x,u) v hv W hW)
  filter_upwards [hM,hp x u hu (U ∩ N) (inter_mem hU hN)] with y hy hy'
  rintro ⟨a,b⟩ ⟨ha',_⟩
  obtain ⟨w,hw,hz⟩ := hy' _ ha'
  have hw' := hm (show (y,w) ∈ M ×ˢ N from ⟨hy,hw.2⟩)
  obtain ⟨t,ht⟩ : ∃ t, ((y,w),t) ∈ R := by
    obtain ⟨⟨z,t⟩,hz',he⟩ := ha hz
    exact ⟨t,by change z = (y,w) at he; rwa [← he]⟩
  obtain ⟨c,hc,hc'⟩ := hw' t ht
  exact ⟨(w,c),hh ⟨hw.1,hc⟩,hz,hc'⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def OpenPiece (S : Set (E × F)) := Semi (fun z => z ∈ S) ∧ OpenFibers S

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma open_piece_trans {R : Set ((E × F) × ℝ)} {A : Set (E × F)}
    (hr : Strip R) (hp : OpenPiece A) (ha : A ⊆ Prod.fst '' R) :
    OpenPiece (intersectBase R A) := by
  have hf : PMap (fun z : E × F × ℝ => (z.1,z.2.1)) :=
    PMap.fst.prod (PMap.fst.comp PMap.snd)
  exact ⟨(hp.1.preimage hf).and (hr.1.preimage (hf.prod (PMap.snd.comp PMap.snd))),
    open_trans hr.2.1 hp.2 ha⟩

end

end StructureCompetition.SemiGeometry
