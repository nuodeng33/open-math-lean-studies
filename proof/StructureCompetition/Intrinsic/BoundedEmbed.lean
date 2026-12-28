module

public import StructureCompetition.Intrinsic.FamilyDistances
public import StructureCompetition.Intrinsic.BalancedChart
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! The unit-ball homeomorphism in polynomial coordinates has an exact semialgebraic graph. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Reduction
open RealProjection SemiGeometry Metric Module
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type} [TopologicalSpace P] {e : P → E} {M R : Set P}

def bounded (x : E) : Model (finrank ℝ E) := (Homeomorph.unitBall (coords E x)).val

theorem bounded_embed : IsEmbedding (bounded (E := E)) :=
  IsEmbedding.subtypeVal.comp
    (Homeomorph.unitBall.isEmbedding.comp (coords E).toHomeomorph.isEmbedding)

omit [TopologicalSpace P] in
theorem bounded_range (e : P → E) : Bornology.IsBounded (range (bounded ∘ e)) :=
  (isBounded_ball (x := (0 : Model (finrank ℝ E))) (r := 1)).subset
    (by rintro _ ⟨p,rfl⟩;exact (Homeomorph.unitBall (coords E (e p))).property)

lemma bounded_iff (x : E) (y : Model (finrank ℝ E)) :
    bounded x = y ↔ ∃ t : ℝ, t = dist (coords E x) 0 ∧
      ∃ s : ℝ, 0 < s ∧ s^2 = 1+t^2 ∧ s • y = coords E x := by
  let z := coords E x
  let a := Real.sqrt (1+‖z‖^2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have he : a^2 = 1+‖z‖^2 := Real.sq_sqrt (by positivity)
  change a⁻¹ • z = y ↔ _
  rw [dist_zero_right]
  constructor
  · rintro rfl
    exact ⟨_,rfl,a,ha,he,smul_inv_smul₀ ha.ne' _⟩
  rintro ⟨_,rfl,s,hs,eq,h⟩
  have eq' : s = a := by
    change s^2 = 1+‖z‖^2 at eq
    nlinarith
  subst s
  change a • y = z at h
  exact (congrArg (fun w => a⁻¹ • w) h.symm).trans (inv_smul_smul₀ ha.ne' _)

theorem semi_bounded : Semi (fun z : E × Model (finrank ℝ E) => bounded z.1 = z.2) := by
  let W := (E × Model (finrank ℝ E)) × ℝ
  have hx : PMap (fun z : W => coords E z.1.1) :=
    (PMap.linear (coords E).toLinearMap).comp (PMap.fst.comp PMap.fst)
  have hy : PMap (fun z : W => z.1.2) := PMap.snd.comp PMap.fst
  have ht : IsPoly (fun z : W => z.2) := PMap.snd.scalar
  have hs : IsPoly (fun z : W × ℝ => z.2) := PMap.snd.scalar
  have hd := (model_balls _).graph hx (PMap.const 0) ht
  have he := (hs.pow 2).eq ((IsPoly.const 1).add ((ht.comp PMap.fst).pow 2))
  have hm := semi_eq (PMap.smul hs (hy.comp PMap.fst)) (hx.comp PMap.fst)
  exact (hd.and (hs.positive.and (he.and hm)).exists_real).exists_real.congr
    (fun z => (bounded_iff z.1 z.2).symm)

end Reduction

end
end StructureCompetition.Intrinsic
