module

public import StructureCompetition.Intrinsic.FamilyGap
public import StructureCompetition.Intrinsic.PatchSemi

/-! Uniform power comparison of distances to concentric compact pieces. -/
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

open PowerEstimate

lemma radii (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R : Chain (n+1), (∀ i, R i ∈ Ioc 0 ρ) ∧ ∀ i : Fin n, R i.castSucc < R i.succ := by
  let r := ρ / ((n:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨fun i => r*((i.val:ℝ)+1),fun i => ⟨by positivity,?_⟩,fun i => ?_⟩
  · have le : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    exact (mul_le_mul_of_nonneg_left (add_le_add_left le 1) hr.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hr

lemma far.mono {J : Finset ι} {x : E} {r R : ℝ} (h : far c J x R) (le : r ≤ R) :
    far c J x r := fun v hv => h v (hv.trans le)

variable [FiniteDimensional ℝ Y]

theorem Data.radii_gap (D : Data c f L) (J : Finset ι) (n : ℕ) (hn : finrank ℝ Y ≤ n) :
    ∃ B : ℕ, 0 < B ∧ ∀ (x : E) (R : Chain (n+1)), ∃ δ > (0:ℝ), ∀ y : Y,
      infDist y (centerSet c f J x (R 0)) < δ →
      (∀ i, 0 < infDist y (centerSet c f J x (R i))) →
        ∃ i : Fin n, infDist y (centerSet c f J x (R i.castSucc))^B <
          infDist y (centerSet c f J x (R i.succ)) := by
  let W := E × Chain (n+1)
  let S := fun (p : W) i => centerSet c f J p.1 (p.2 i)
  have h : ∀ i, Semi (fun z : W × Y => z.2 ∈ S z.1 i) := by
    intro i
    have hx : PMap (fun z : W × Y => z.1.1) := PMap.fst.comp PMap.fst
    have hr : PMap (fun z : W × Y => z.1.2) := PMap.snd.comp PMap.fst
    exact D.center_semi hx ((PMap.proj i).comp hr).scalar PMap.snd
  obtain ⟨B,hB,hg⟩ := PowerEstimate.family_gap D.balls S hn h
  exact ⟨B,hB,fun x R => hg (x,R)⟩

end Lift

end
end StructureCompetition.Intrinsic
