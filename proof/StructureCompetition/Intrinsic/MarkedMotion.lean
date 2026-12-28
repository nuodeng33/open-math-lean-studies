module

public import StructureCompetition.Intrinsic.ScaleConstraint

/-! The top positive vertex persists, so the motion stays in both marked subsets. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace BalancedChart
open Marked RealProjection SemiGeometry Geometric
open scoped Classical
variable {P E V : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype V] [PartialOrder V] {e : P → E} {M R : Set P} (d : BalancedChart e M R V)

lemma original (x : M) : d.b x.val ∈ stratum d.K d.good :=
  d.good_eq.subset (mem_image_of_mem d.b x.property)

lemma positive_mass (s : I) (x : M) : 0 < mass d.good s (d.b x.val) := by
  obtain ⟨hx,i,hi,hg⟩ := d.original x
  exact mass_pos (d.simplex _ hx) s.property hi hg.1

def moved (s : I) (x : M) := Marked.normalize d.good s (d.b x.val)

lemma inside (s : I) (x : M) : d.moved s x ∈ d.K :=
  let member := (d.original x).1
  let norm := d.simplex _ member
  d.faces _ member _ (normalized_move norm s.property (d.positive_mass s x))
    (support_move _ norm _)

lemma fixed_top (s : I) (x : M) {i : V} (hi : i ∈ d.good)
    (hg : IsGreatest (support (d.b x.val)) i) :
    IsGreatest (support (d.moved s x)) i := by
  have hn := d.simplex _ (d.original x).1
  constructor
  · change 0 < weight d.good s (d.b x.val) i / _
    rw [weight,ite_eq_left hi]
    exact div_pos hg.1 (d.positive_mass s x)
  exact fun _ hj => hg.2 (support_move _ hn _ hj)

lemma preserve (s : I) (x : M) {S : Set V} (hx : d.b x.val ∈ stratum d.K S) :
    d.moved s x ∈ stratum d.K S := by
  obtain ⟨_,i,hi,hg⟩ := d.original x
  obtain ⟨_,j,hj,hg'⟩ := hx
  have eq := hg'.unique hg
  exact ⟨d.inside s x,i,eq ▸ hj,d.fixed_top s x hi hg⟩

lemma return_point (s : I) (x : M) : ∃ y : M, d.b y.val = d.moved s x := by
  obtain ⟨y,hy,eq⟩ := d.good_eq.symm.subset (d.preserve s x (d.original x))
  exact ⟨⟨y,hy⟩,eq⟩

def turn (s : I) (x : M) := (d.return_point s x).choose

lemma turn_eq (s : I) (x : M) : d.b (d.turn s x).val = d.moved s x :=
  (d.return_point s x).choose_spec

lemma turn_zero (x : M) : d.turn 0 x = x := by
  apply Subtype.ext
  apply d.embedding.injective
  rw [d.turn_eq,moved]
  exact start _ (d.simplex _ (d.original x).1)

lemma turn_robust (s : I) (x : M) (hx : x.val ∈ R) : (d.turn s x).val ∈ R := by
  have hm := d.preserve s x (d.robust_eq.subset (mem_image_of_mem d.b hx))
  rw [← d.turn_eq] at hm
  exact (Set.preimage_image_eq _ d.embedding.injective).subset (d.robust_eq.symm.subset hm)

end BalancedChart

end
end StructureCompetition.Intrinsic
