module

public import StructureCompetition.Intrinsic.LiftFrame

/-! Defining the centers and the two open-parameter tests by finite polynomial conditions. -/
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

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {x v : W → E} {r t a : W → ℝ} {J : Finset ι}

omit [FiniteDimensional ℝ W] in
lemma semi_zero {g : W → ℝ} (hg : Scalar g) : Semi (fun w => g w = 0) :=
  ((hg.le (Scalar.constant 0)).and ((Scalar.constant 0).le hg)).congr
    fun _ => le_antisymm_iff.symm

theorem patch_semi (h : Definable c) (hv : PMap v) (hx : PMap x) (hr : IsPoly r) :
    Semi (fun w => v w ∈ patch c J (x w) (r w)) := by
  have hC := PMap.linear (coords E).toLinearMap
  refine ((model_balls _).le (hC.comp hv) (hC.comp hx) hr).and ?_
  exact Semi.all_finset J (p := fun i w => c.r i (v w) = 0 ∧ c.h i (v w) = 0) fun i _ =>
    (semi_zero ((h.1 i).pre hv)).and (semi_zero ((h.2 i).pre hv))

theorem narrow_semi (h : Definable c) (hv : PMap v) (hx : PMap x)
    (hr : IsPoly r) (ht : IsPoly t) :
    Semi (fun w => v w ∈ narrow c J (x w) (r w) (t w)) := by
  refine (semi_gap hv hx hr).and ?_
  exact Semi.all_finset J (p := fun i w => c.h i (v w) < t w) fun i _ =>
    ((Scalar.polynomial ht).le ((h.2 i).pre hv)).neg.congr fun _ => not_le

theorem buffer_semi (h : Definable c) (hv : PMap v) (hx : PMap x)
    (hr : IsPoly r) (ht : IsPoly t) (ha : IsPoly a) (N k : ℕ) :
    Semi (fun w => v w ∈ buffer c J (x w) (r w) N k (t w) (a w)) := by
  refine (semi_gap hv hx hr).and ?_
  exact Semi.all_finset J (p := fun i w =>
    c.h i (v w)^N < t w ∧ a w * c.h i (v w)^k ≤ c.r i (v w)) fun i _ =>
      (((Scalar.polynomial ht).le (((h.2 i).pre hv).pow N)).neg.congr fun _ => not_le).and
        (((Scalar.polynomial ha).mul (((h.2 i).pre hv).pow k)).le ((h.1 i).pre hv))

variable {y : W → Y}

omit [FiniteDimensional ℝ W] in
lemma Data.image (D : Data c f L) {A : W → Set E}
    (h : Semi (fun z : W × E => z.2 ∈ A z.1)) (hy : PMap y) :
    Semi (fun w => y w ∈ f '' (A w ∩ c.domain)) := by
  have hh := D.graph.preimage ((PMap.snd (E := W) (F := E)).prod (hy.comp PMap.fst))
  refine (h.and hh).exists_vector.congr ?_
  intro w
  exact ⟨fun ⟨v,ha,hv,eq⟩ => ⟨v,⟨ha,hv⟩,eq⟩,fun ⟨v,⟨ha,hv⟩,eq⟩ => ⟨v,ha,hv,eq⟩⟩

lemma Data.center_semi (D : Data c f L) (hx : PMap x) (hr : IsPoly r) (hy : PMap y) :
    Semi (fun w => y w ∈ centerSet c f J (x w) (r w)) :=
  D.image (A := fun w => patch c J (x w) (r w))
    (patch_semi D.rule PMap.snd (hx.comp PMap.fst) (hr.comp PMap.fst)) hy

end Lift

end
end StructureCompetition.Intrinsic
