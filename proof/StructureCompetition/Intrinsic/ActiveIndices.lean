module

public import StructureCompetition.Intrinsic.LiftFrame

/-! Shrinking an ambient neighborhood keeps every inactive constraint strictly positive. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Lift
open RealProjection SemiGeometry Metric Module
open scoped Classical
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type} {c : HeightRule E ι} {f : E → Y} {L : Set Y}

variable [Fintype ι]

def active (c : HeightRule E ι) (x : E) := Finset.univ.filter (fun i => c.r i x = 0)

def pointLift (c : HeightRule E ι) (f : E → Y) (L : Set Y) (k : ℕ) (x : E) :=
  ∀ U ∈ 𝓝 x, f '' (U ∩ c.testSet k x) ∈ 𝓝[L] (f x)

def Valid (c : HeightRule E ι) (f : E → Y) (L : Set Y) (k m : ℕ) :=
  ∀ x ∈ c.domain, (active c x).card ≤ m → pointLift c f L k x

variable {x : E} {k j m : ℕ} {J : Finset ι} {r R : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp] lemma active_mem {i : ι} : i ∈ active c x ↔ c.r i x = 0 := by
  simp [active]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ Y] [Fintype ι] in
lemma pointLift.mono (h : pointLift c f L k x) (le : k ≤ j) : pointLift c f L j x :=
  fun U hu => mem_of_superset (h U hu)
    (image_mono (inter_subset_inter_right U (c.test_mono k le x)))

omit [NormedSpace ℝ Y] [NormedAddCommGroup Y] in
lemma center_self (hx : x ∈ c.domain) (eq : active c x = J) (hr : 0 ≤ r) :
    f x ∈ centerSet c f J x r := by
  refine ⟨x,⟨⟨by rwa [gap_self],fun i hi => ?_⟩,hx⟩,rfl⟩
  have he := active_mem.mp (eq.symm ▸ hi : i ∈ active c x)
  exact ⟨he,hx i he⟩

lemma small_far (c : HeightRule E ι) (x : E) {U : Set E} (hu : U ∈ 𝓝 x) :
    ∃ R > (0:ℝ), far c (active c x) x R ∧ ∀ v, gap v x ≤ R → v ∈ U := by
  have hs : ∀ᶠ v in 𝓝 x, ∀ i, i ∉ active c x → 0 < c.r i v := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ active c x
    · exact Eventually.of_forall fun _ hn => False.elim (hn hi)
    have hp := lt_of_le_of_ne (c.nr i x) (Ne.symm (mt active_mem.mpr hi))
    exact ((c.cr i).continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hv _ => hv
  obtain ⟨δ,hδ,h⟩ := gap_small (inter_mem hu hs)
  exact ⟨δ/2,half_pos hδ,fun v hv => (h v (hv.trans_lt (half_lt_self hδ))).2,
    fun v hv => (h v (hv.trans_lt (half_lt_self hδ))).1⟩

end Lift

end
end StructureCompetition.Intrinsic
