module

public import StructureCompetition.Intrinsic.ComponentMenus
public import StructureCompetition.Intrinsic.EmbeddedLifts

/-! The proper presentation, positive part, and preservation of connected components in one statement. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {P ι : Type} [TopologicalSpace P] {E Y : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma HeightRule.connected_fiber (c : HeightRule P ι) (k : ℕ) (x : P) :
    IsConnected ((c.project k) ⁻¹' {x}) := by
  obtain ⟨a,ha,eq⟩ := c.vertical_interval k x
  have hc : IsConnected (c.vertical k x) := eq.symm ▸ isConnected_Icc ha.1
  let := isConnected_iff_connectedSpace.mp hc
  let g : c.vertical k x → c.space k := fun s => ⟨(x,⟨s.val,s.property.1⟩),s.property.2⟩
  have hg : Continuous g :=
    (continuous_const.prodMk (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  have he : (c.project k) ⁻¹' {x} = range g := by
    ext z
    constructor
    · rintro (h : c.project k z = x)
      subst x
      exact ⟨⟨z.val.2.val,z.val.2.property,z.property⟩,rfl⟩
    exact fun ⟨s,h⟩ => h ▸ (show g s ∈ (c.project k) ⁻¹' {x} from rfl)
  rw [he]
  exact isConnected_range hg

structure Realizes (e : P → E) (f : P → Y) (M : Set P) (L : Set Y)
    (c : HeightRule P ι) (k : ℕ) : Prop where
  exponent : 0 < k
  domain : c.domain = M
  closed : IsClosed (c.space k)
  presentation : Presents e (c.project k)
  proper : IsProperMap (c.project k)
  section_continuous : Continuous (c.base k)
  section_id : c.project k ∘ c.base k = id
  connected : ∀ x, IsConnected ((c.project k) ⁻¹' {x})
  intervals : ∀ x, ∃ b ∈ Icc (0:ℝ) 1, c.height k '' ((c.project k) ⁻¹' {x}) = Icc 0 b
  collapse : Nonempty ((ContinuousMap.id (c.space k)).HomotopyWith (c.retract k)
    (fun u => (∀ z, c.project k (u z) = c.project k z) ∧ ∀ x, u (c.base k x) = c.base k x))
  positive : IsOpen (c.positive k)
  image : c.project k '' c.positive k = M
  active : c.Lifts k f L
  open_output : ∀ z ∈ c.positive k, ∀ U ∈ 𝓝 z,
    (f ∘ c.project k) '' (U ∩ c.positive k) ∈ 𝓝[L] (f (c.project k z))
  components : ∀ A : Set (c.space k), c.positive k ⊆ A → A ⊆ c.project k ⁻¹' M →
    Contact.Matches (c.project k) A M

end
end StructureCompetition.Intrinsic
