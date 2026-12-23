module

public import StructureCompetition.Intrinsic.CompactLevels
public import StructureCompetition.Intrinsic.ShellTests
public import StructureCompetition.Intrinsic.PowerBounds

/-! Uniform power control of the vanishing constraints for a first lift in each shell. -/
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

variable {J : Finset ι} {x : E} {r R : ℝ} {B : ℕ}

lemma narrow_mem {v : E} {s : ℝ} (hv : v ∈ patch c J x r) (le : r < R) (hs : 0 < s) :
    narrow c J x R s ∈ 𝓝 v := by
  have h : ∀ᶠ u in 𝓝 v, ∀ i ∈ J, c.h i u < s := by
    rw [Finset.eventually_all]
    intro i hi
    have lt : c.h i v < s := (hv.2 i hi).2.trans_lt hs
    exact (c.ch i).continuousAt.eventually (gt_mem_nhds lt)
  exact inter_mem ((gap_cont x).continuousAt.eventually (gt_mem_nhds (hv.1.trans_lt le))) h

lemma Data.tube (D : Data c f L) (hf : far c J x R) (h : (centerSet c f J x r).Nonempty)
    (le : r < R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), firstTest c f L J B ((x,r,R),s,t) := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have loc : ∀ y ∈ centerSet c f J x r,
      f '' (narrow c J x R s ∩ c.domain) ∈ 𝓝[L] y := by
    rintro _ ⟨v,⟨hv,hd⟩,rfl⟩
    exact D.push v hd _ (narrow_mem hv le hs)
  filter_upwards [image_tube (B := B) (D.compact_center hf le.le) h loc] with t ht y hy
  exact ht y hy.1 hy.2

def initial (c : HeightRule E ι) (f : E → Y) (L : Set Y) (J : Finset ι)
    (B N : ℕ) (x : E) (r R t : ℝ) :=
  ∀ y ∈ shell c f L J x r R B t, ∃ v ∈ c.domain, f v = y ∧
    gap v x < R ∧ ∀ i ∈ J, c.h i v ^ N < t

variable [FiniteDimensional ℝ Y]

lemma Data.initial_step (D : Data c f L) (J : Finset ι) (B : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (x : E) (r R : ℝ), far c J x R →
      (centerSet c f J x r).Nonempty → r < R →
        ∀ᶠ t in 𝓝[>] (0:ℝ), initial c f L J B N x r R t := by
  obtain ⟨N,hN,h⟩ := PowerEstimate.horizontal (D.first J B)
  refine ⟨N,hN,fun x r R hf hn le => ?_⟩
  filter_upwards [h (x,r,R) (D.tube hf hn le)] with t ht y hy
  obtain ⟨s,_,eq,hs⟩ := ht
  obtain ⟨v,⟨⟨hv,hh⟩,hd⟩,he⟩ := hs y ⟨hy.1,hy.2.2⟩
  exact ⟨v,hd,he,hv,fun i hi =>
    (pow_lt_pow_left₀ (hh i hi) (c.nh i v) hN.ne').trans_eq eq⟩

end Lift

end
end StructureCompetition.Intrinsic
