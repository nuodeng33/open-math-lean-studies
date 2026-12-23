module

public import StructureCompetition.Intrinsic.PatchSemi
public import StructureCompetition.Intrinsic.PowerBounds

/-! Approach a semialgebraic piece with simultaneous control of all active constraints. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
open RealProjection SemiGeometry
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} {c : HeightRule E ι} {S : Set E} {k : ℕ}

def Visit (c : HeightRule E ι) (S : Set E) (z : E × ℝ × ℝ) :=
  ∃ v ∈ S, gap v z.1 < z.2.1 ∧ ∀ i, (c.h i z.1 = 0 → c.h i v < z.2.1) ∧
    (c.r i v = 0 ∨ z.2.2 ≤ c.r i v)

variable [Finite ι]

lemma visit_semi (h : Definable c) (hs : Semi (fun x => x ∈ S)) : Semi (Visit c S) := by
  let W := (E × ℝ × ℝ) × E
  have hv : PMap (fun z : W => z.2) := PMap.snd
  have hx : PMap (fun z : W => z.1.1) := PMap.fst.comp PMap.fst
  have hu : IsPoly (fun z : W => z.1.2.1) := (PMap.fst.comp (PMap.snd.comp PMap.fst)).scalar
  have ht : IsPoly (fun z : W => z.1.2.2) := (PMap.snd.comp (PMap.snd.comp PMap.fst)).scalar
  have all : Semi (fun z : W => ∀ i, (c.h i z.1.1 = 0 → c.h i z.2 < z.1.2.1) ∧
      (c.r i z.2 = 0 ∨ z.1.2.2 ≤ c.r i z.2)) :=
    Semi.all_finite (p := fun i (z : W) =>
      (c.h i z.1.1 = 0 → c.h i z.2 < z.1.2.1) ∧ (c.r i z.2 = 0 ∨ z.1.2.2 ≤ c.r i z.2))
      fun i => ((Lift.semi_zero ((h.2 i).pre hx)).imp
        (((Scalar.polynomial hu).le ((h.2 i).pre hv)).neg.congr fun _ => not_le)).and
        ((Lift.semi_zero ((h.1 i).pre hv)).or ((Scalar.polynomial ht).le ((h.1 i).pre hv)))
  exact ((hs.preimage hv).and ((semi_gap hv hx hu).and all)).exists_vector

lemma visit_small (c : HeightRule E ι) {x : E} (hx : x ∈ closure S) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), Visit c S (x,s,t) := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have near : ∀ᶠ v in 𝓝 x, ∀ i, c.h i x = 0 → c.h i v < s := by
    rw [eventually_all]
    intro i
    by_cases he : c.h i x = 0
    · filter_upwards [(c.ch i).continuousAt.eventually
        (gt_mem_nhds (show c.h i x < s from he.trans_lt hs))] with v hv _
      exact hv
    exact Eventually.of_forall fun _ hf => False.elim (he hf)
  obtain ⟨v,⟨hgap,hv⟩,hS⟩ := mem_closure_iff_nhds.mp hx _ (inter_mem (gap_nhds hs) near)
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, c.r i v = 0 ∨ t ≤ c.r i v := by
    rw [eventually_all]
    intro i
    rcases (c.nr i v).eq_or_lt with eq|pos
    · exact Eventually.of_forall fun _ => Or.inl eq.symm
    filter_upwards [Ioc_mem_nhdsGT pos] with _ ht
    exact Or.inr ht.2
  exact small.mono fun _ ht => ⟨v,hS,hgap,fun i => ⟨hv i,ht i⟩⟩

end Contact

end
end StructureCompetition.Intrinsic
