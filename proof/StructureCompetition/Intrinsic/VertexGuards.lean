module

public import StructureCompetition.Intrinsic.StableEquivalence

/-! An ambient guard for the entire closed complex and one nonnegative test per bad vertex. -/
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

lemma vector_balls (V : Type) [Fintype V] : Balls (V → ℝ) := by
  let A := ((V → ℝ) × (V → ℝ)) × ℝ
  have hd : IsPoly (fun z : A => z.2) := PMap.snd.scalar
  have hx : PMap (fun z : A => z.1.1) := PMap.fst.comp PMap.fst
  have hy : PMap (fun z : A => z.1.2) := PMap.snd.comp PMap.fst
  have h : Semi (fun z : A => ∀ i, dist (z.1.1 i) (z.1.2 i) ≤ z.2) :=
    Semi.all_finite (p := fun (i : V) (z : A) => dist (z.1.1 i) (z.1.2 i) ≤ z.2)
      (fun i => balls_real.le ((PMap.proj i).comp hx) ((PMap.proj i).comp hy) hd)
  exact (((IsPoly.const 0).le hd).and h).congr fun _ =>
    ⟨fun ⟨hp,hz⟩ => (dist_pi_le_iff hp).mpr hz,fun hz =>
      ⟨dist_nonneg.trans hz,(dist_pi_le_iff (dist_nonneg.trans hz)).mp hz⟩⟩

omit [PartialOrder V] in
lemma closed_guard (hc : IsClosed K) (hs : Semi (fun z => z ∈ K)) :
    ∃ h : (V → ℝ) → ℝ, Scalar h ∧ ∀ x, h x ∈ Icc 0 1 ∧ (h x = 0 ↔ x ∈ K) := by
  rcases K.eq_empty_or_nonempty with eq|hn
  · subst K
    exact ⟨fun _ => 1,Scalar.constant _,fun _ => by simp⟩
  refine ⟨fun x => min 1 (infDist x K),⟨continuous_const.min (continuous_infDist_pt K),
    (vector_balls V).cap_graph hs hn PMap.fst PMap.snd.scalar⟩,fun x => ?_⟩
  refine ⟨⟨le_min zero_le_one infDist_nonneg,min_le_left _ _⟩,?_⟩
  rw [hc.mem_iff_infDist_zero hn]
  exact ⟨fun h => le_antisymm (le_of_not_gt fun hp => (lt_min one_pos hp).ne' h)
    infDist_nonneg,fun eq => by simp [eq]⟩

def trim (a : ℝ) := min 1 (max 0 a)
def higher (i : V) := Finset.univ.filter (fun j => i < j)
def above (i : V) (x : V → ℝ) := ∑ j ∈ higher i, trim (x j)

omit [PartialOrder V] in
lemma trim_scalar (i : V) : Scalar (fun x : V → ℝ => trim (x i)) :=
  (Scalar.constant _).min_value
    ((Scalar.constant _).max_value (Scalar.polynomial (PMap.proj i).scalar))

omit [PartialOrder V] [Fintype V] in
lemma sum_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset V) {f : V → E → ℝ} (h : ∀ i, Scalar (f i)) :
    Scalar (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (Scalar.constant (E := E) 0)
  | @insert i s hi prev => simpa only [Finset.sum_insert hi] using (h i).add prev

lemma above_scalar (i : V) : Scalar (above i) :=
  sum_scalar (higher i) (f := fun j (x : V → ℝ) => trim (x j)) trim_scalar

end Marked

end
end StructureCompetition.Intrinsic
