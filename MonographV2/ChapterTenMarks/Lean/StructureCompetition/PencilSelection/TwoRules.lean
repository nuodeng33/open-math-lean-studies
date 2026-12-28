module

public import StructureCompetition.PencilSelection.ActualProgram

/-!
# Exactly two rules for a guarded pencil with at most one original mark

PENCIL-SELECTION.md §3. The obstruction to one rule requires
only two continuous finite position functions and the actual
product incidences, even when the operands have no fixed bound.
For the upper estimate both functions include all four operands.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def OnePositionRule (P : Prefix) (F G : ℝ[X]) : Prop :=
  ∃ s t : Pair → ℝ,
    (∀ v : Pair, v ≠ 0 → ContinuousAt s v ∧ ContinuousAt t v) ∧
    (∀ k : ℝ, k ≠ 0 → ∀ v : Pair, s (k • v) = s v ∧ t (k • v) = t v) ∧
    ∀ x, atPositions P F G x (s (1,x)) (t (1,x))

theorem direction_bound {s : Pair → ℝ} (h : ∀ v, v ≠ 0 → ContinuousAt s v)
    (hg : ∀ k : ℝ, k ≠ 0 → ∀ v : Pair, s (k • v) = s v) :
    ∃ B : ℝ, ∀ x : ℝ, |s (1,x)| ≤ B := by
  have hc : ContinuousOn s (Metric.sphere (0:Pair) 1) := by
    intro v hv
    rw [Metric.mem_sphere,dist_zero_right] at hv
    have hn := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
    exact (h v hn).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  refine ⟨B,fun x => ?_⟩
  have hx : ((1,x):Pair) ≠ 0 := fun he => one_ne_zero (congrArg Prod.fst he)
  simpa only [hg _ (inv_ne_zero (norm_ne_zero_iff.mpr hx)),Real.norm_eq_abs] using
    hB _ (projective_unit hx)

variable {P : Prefix} {F G : ℝ[X]}

theorem one_position_impossible (hf : F.Monic) (hd : F.natDegree = 24)
    (hg : G.Monic) (he : G.natDegree = 20)
    (hu : ∀ x y, mark P F G x → mark P F G y → x = y) : ¬ OnePositionRule P F G := by
  rintro ⟨s,t,hc,hs,hp⟩
  have hn (x : ℝ) : ((1,x):Pair) ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  have hd' (f : Pair → ℝ) (h : ∀ v, v ≠ 0 → ContinuousAt f v) :
      Continuous (fun x : ℝ => f (1,x)) := continuous_iff_continuousAt.mpr fun x =>
    (h _ (hn x)).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have h₁ := fun z hz => (hc z hz).1
  have h₂ := fun z hz => (hc z hz).2
  exact no_single_rule hf hd hg he hu (hd' s h₁) (hd' t h₂)
    (direction_bound h₁ (fun k hk v => (hs k hk v).1))
    (direction_bound h₂ (fun k hk v => (hs k hk v).2)) hp

theorem exactly_two_rules {D : Chart} {a b : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hb : GoodRoot D P b) (hne : a ≠ b)
    (hi : GoodInfinity D P) (hr : Realizes P F G D)
    (hf : F.Monic) (hd : F.natDegree = 24) (hg : G.Monic) (he : G.natDegree = 20)
    (hu : ∀ x y, mark P F G x → mark P F G y → x = y) :
    (∀ R, TwoRules P F G R) ∧ ¬ OnePositionRule P F G :=
  ⟨two_rules hh ha hb hne hi hr,one_position_impossible hf hd hg he hu⟩

end
end StructureCompetition.PencilSelection
