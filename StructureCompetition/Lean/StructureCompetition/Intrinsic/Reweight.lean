module

public import StructureCompetition.Intrinsic.MarkedDomain

/-! The normalization mass stays positive and the motion never enlarges the support. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Marked
open RealProjection SemiGeometry Metric
open scoped Classical
variable {V : Type} [Fintype V] [PartialOrder V]
  {x y : V → ℝ} {K : Set (V → ℝ)} {D : Set V}

def weight (D : Set V) (t : ℝ) (x : V → ℝ) (i : V) :=
  if i ∈ D then x i else (1-t) * x i

def mass (D : Set V) (t : ℝ) (x : V → ℝ) := ∑ i, weight D t x i

def normalize (D : Set V) (t : ℝ) (x : V → ℝ) : V → ℝ :=
  fun i => weight D t x i / mass D t x

variable {t : ℝ}

omit [PartialOrder V] in
lemma weight_floor (D : Set V) (hn : normalized x) (ht : 0 ≤ t) (i : V) :
    (1-t) * x i ≤ weight D t x i := by
  unfold weight
  split
  · exact mul_le_of_le_one_left (hn.1 i) (sub_le_self _ ht)
  exact le_rfl

omit [PartialOrder V] in
lemma mass_floor (D : Set V) (hn : normalized x) (ht : 0 ≤ t) :
    1-t ≤ mass D t x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => weight_floor D hn ht i)
  rwa [← Finset.mul_sum,hn.2,mul_one] at h

omit [PartialOrder V] in
lemma weight_nn (D : Set V) (hn : normalized x) (ht : t ∈ Icc (0:ℝ) 1) (i : V) :
    0 ≤ weight D t x i :=
  (mul_nonneg (sub_nonneg.mpr ht.2) (hn.1 i)).trans (weight_floor D hn ht.1 i)

omit [PartialOrder V] in
lemma mass_pos (hn : normalized x) (ht : t ∈ Icc (0:ℝ) 1)
    {i : V} (hi : i ∈ D) (hx : i ∈ support x) :
    0 < mass D t x := by
  have h : 0 < weight D t x i := by rw [weight,ite_eq_left hi];exact hx
  exact h.trans_le (Finset.single_le_sum (f := weight D t x)
    (fun j _ => weight_nn D hn ht j) (Finset.mem_univ _))

omit [PartialOrder V] in
lemma normalized_move (hn : normalized x) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : 0 < mass D t x) : normalized (normalize D t x) := by
  refine ⟨fun i => div_nonneg (weight_nn D hn ht i) hp.le,?_⟩
  rw [show (∑ i, normalize D t x i) = mass D t x / mass D t x by
        simp only [normalize,← Finset.sum_div,mass],div_self hp.ne']

omit [PartialOrder V] in
lemma support_move (D : Set V) (hn : normalized x) (t : ℝ) :
    support (normalize D t x) ⊆ support x := by
  intro i hi
  by_contra h
  have hz := le_antisymm (le_of_not_gt (show ¬0 < x i from h)) (hn.1 i)
  have hp : 0 < normalize D t x i := hi
  simp [normalize,weight,hz] at hp

omit [PartialOrder V] in
lemma start (D : Set V) (hn : normalized x) : normalize D 0 x = x := by
  have eq : weight D 0 x = x := funext fun _ => by simp [weight]
  funext i
  simp only [normalize,mass,eq,hn.2,div_one]

omit [PartialOrder V] [Fintype V] in
lemma finish (D : Set V) {i : V} (hi : i ∉ D) (x : V → ℝ) : weight D 1 x i = 0 := by
  simp [weight,hi]

end Marked

end
end StructureCompetition.Intrinsic
