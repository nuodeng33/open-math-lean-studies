module

public import StructureCompetition.IntrinsicExamples.Identity
public import Mathlib.Topology.Connected.Clopen

/-! The actual two components of the robust locus in the open-surjective example. -/
@[expose] public section
namespace StructureCompetition.IntrinsicExamples
open Set Filter Topology RealProjection
open scoped Classical
noncomputable section

abbrev LeftHalf := ↥(Iio (1/2:ℝ))
abbrev RightHalf := ↥(Ioi (-1/2:ℝ))
abbrev TwoSheets := LeftHalf ⊕ RightHalf

def forget : TwoSheets → ℝ := Sum.elim Subtype.val Subtype.val

def targets : Set ℝ := {-1,1}

def sheet (b : Bool) : Set TwoSheets :=
  if b then range Sum.inl else range Sum.inr

def half (b : Bool) : Set ℝ :=
  if b then Iio (1/2:ℝ) else Ioi (-1/2:ℝ)

theorem forget_properties : Continuous forget ∧ IsOpenMap forget ∧ Function.Surjective forget :=
  ⟨open_surjective_counterexample.1,open_surjective_counterexample.2.1,
    open_surjective_counterexample.2.2.1⟩

theorem forget_full : robustLocus forget = univ := open_full forget_properties.2.1

theorem sheet_connected (b : Bool) : IsConnected (sheet b) := by
  cases b
  · have : ConnectedSpace RightHalf := isConnected_iff_connectedSpace.mp isConnected_Ioi
    exact isConnected_range (continuous_inr (X:=LeftHalf))
  have : ConnectedSpace LeftHalf := isConnected_iff_connectedSpace.mp isConnected_Iio
  exact isConnected_range (continuous_inl (Y:=RightHalf))

theorem sheet_clopen (b : Bool) : IsClopen (sheet b) := by
  cases b
  · exact isClopen_range_inr
  exact isClopen_range_inl

theorem sheet_image (b : Bool) : forget '' sheet b = half b := by
  cases b <;> ext x <;> simp [forget,sheet,half]

theorem sheets_exhaust (x : TwoSheets) : ∃ b, x ∈ sheet b := by
  cases x with
  | inl x => exact ⟨true,mem_range_self x⟩
  | inr x => exact ⟨false,mem_range_self x⟩

theorem component_within {c : ConnectedComponents (robustLocus forget)} {b : Bool}
    {x : TwoSheets} (hc : x ∈ componentSet forget c) (hb : x ∈ sheet b) :
    componentSet forget c ⊆ sheet b :=
  ((isConnected_componentSet forget c).isPreconnected.subset_connectedComponent hc).trans
    ((sheet_clopen b).connectedComponent_subset hb)

theorem sheet_realized (b : Bool) :
    ∃ c : ConnectedComponents (robustLocus forget), componentSet forget c = sheet b := by
  have incl : sheet b ⊆ robustLocus forget := by rw [forget_full];exact subset_univ _
  obtain ⟨c,hc⟩ := connected_subset_robustLocus_subset_component forget (sheet_connected b) incl
  obtain ⟨x,hx⟩ := (sheet_connected b).nonempty
  exact ⟨c,Subset.antisymm (component_within (hc hx) hx) hc⟩

theorem component_realized (c : ConnectedComponents (robustLocus forget)) :
    ∃ b, componentSet forget c = sheet b := by
  obtain ⟨x,hx⟩ := componentSet_nonempty forget c
  obtain ⟨b,hb⟩ := sheets_exhaust x
  obtain ⟨d,hd⟩ := sheet_realized b
  have : c = d := by
    by_contra ne
    exact disjoint_left.mp (componentSet_disjoint_of_ne forget ne) hx (hd.symm ▸ hb)
  exact ⟨b,this.symm ▸ hd⟩

theorem actual_sheets : ∃ e : Bool ≃ ConnectedComponents (robustLocus forget),
    ∀ b, componentSet forget (e b) = sheet b ∧ forget '' componentSet forget (e b) = half b := by
  choose f hf using sheet_realized
  have inj : Function.Injective f := by
    intro a b h
    have eq : half a = half b := by rw [←sheet_image,←sheet_image,←hf,←hf,h]
    have e := Set.ext_iff.mp eq 1
    cases a <;> cases b <;> first | rfl | norm_num [half] at e
  have sur : Function.Surjective f := by
    intro c
    obtain ⟨b,hb⟩ := component_realized c
    obtain ⟨x,hx⟩ := componentSet_nonempty forget c
    refine ⟨b,?_⟩
    by_contra ne
    exact disjoint_left.mp (componentSet_disjoint_of_ne forget ne) (by rwa [hf,←hb]) hx
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun b => ⟨hf b,by change forget '' componentSet forget (f b) = _;rw [hf,sheet_image]⟩⟩

end
end StructureCompetition.IntrinsicExamples
