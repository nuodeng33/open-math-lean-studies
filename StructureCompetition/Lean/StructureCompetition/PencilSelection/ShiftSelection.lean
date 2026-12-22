module

public import StructureCompetition.PencilSelection.BoundedRules

/-!
# Restore the prescribed upper factor

PENCIL-SELECTION.md §3. Replace F by F+bG+v with v in the
old prefix. Shift both positions by -b and add b times the lower
adjustment to the upper adjustment. Reuse the identical operands.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def shiftDirection (b : ℝ) (v : Pair) : Pair := (v.1,v.2+b*v.1)

def Selection.shift (s : Selection) (b : ℝ) : Selection :=
  ⟨s.x-b,s.y-b,s.d+C b*s.e,s.e,s.p,s.q⟩

def shiftedRule (f : Pair → Selection) (b : ℝ) (v : Pair) :=
  (f (shiftDirection b v)).shift b

theorem shiftDirection_ne {v : Pair} (hv : v ≠ 0) (b : ℝ) : shiftDirection b v ≠ 0 := by
  intro h
  have hx : v.1 = 0 := congrArg Prod.fst h
  have hy : v.2+b*v.1 = 0 := congrArg Prod.snd h
  rw [hx,mul_zero,add_zero] at hy
  exact hv (Prod.ext hx hy)

theorem shiftDirection_analytic (v : Pair) (b : ℝ) :
    ContDiffAt ℝ ω (shiftDirection b) v := by unfold shiftDirection; fun_prop

variable {P : Prefix} {F G w : ℝ[X]} {R b : ℝ} {s : Selection} {v : Pair}

theorem IsMark.shift {t : ℝ} {g : Partners}
    (h : IsMark P (F+s.d) (G+s.e) t g) (b : ℝ) (hw : w ∈ P.V) :
    IsMark P (F+C b*G+w+(s.shift b).d) (G+(s.shift b).e) (t-b) g := by
  refine { h with old := ?_ }
  convert P.V.add_mem h.old hw using 1
  dsimp only [Selection.shift]
  rw [map_sub]
  ring

theorem SelectsAt.shift (h : SelectsAt P F G R (shiftDirection b v) s) (hw : w ∈ P.V) :
    SelectsAt P (F+C b*G+w) G R v (s.shift b) := by
  refine ⟨sub_left_inj.ne.mpr h.distinct,?_,P.D.add_mem h.low1 (mul_C_mem b h.low2),h.low2,
    ?_,h.first.shift b hw,h.second.shift b hw⟩
  · dsimp only [Selection.shift]
    rw [sub_sub_sub_cancel_right]
    exact h.sep
  convert h.keeps using 1
  simp only [shiftDirection,Selection.shift,map_add,map_mul]
  ring

theorem HomogeneousRule.shift {f : Pair → Selection} (h : HomogeneousRule f) (b : ℝ) :
    HomogeneousRule (shiftedRule f b) := by
  intro k hk z
  have he : shiftDirection b (k • z) = k • shiftDirection b z := by
    ext <;> simp [shiftDirection]
    ring
  rw [shiftedRule,he,h k hk]
  rfl

theorem GoodNear.shift {f : Pair → Selection}
    (h : GoodNear P F G R id f (shiftDirection b v)) (hw : w ∈ P.V) :
    GoodNear P (F+C b*G+w) G R id (shiftedRule f b) v := by
  filter_upwards [(shiftDirection_analytic v b).continuousAt.tendsto.eventually h] with z hz
  have ha := hz.2.comp (shiftDirection_analytic z b)
  exact ⟨hz.1.shift hw,ha.x.sub contDiffAt_const,ha.y.sub contDiffAt_const,
    ha.d.add (ha.e.scale contDiffAt_const),ha.e,ha.p,ha.q⟩

theorem shifted_two_rules {D : Chart} {a c : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hc : GoodRoot D P c) (hne : a ≠ c)
    (hi : GoodInfinity D P) (hr : Realizes P F G D)
    (hw : w ∈ P.V) (b R : ℝ) : TwoRules P (F+C b*G+w) G R := by
  obtain ⟨g,hg,hcover⟩ := homogeneous_rules hh ha hc hne hi hr R
  refine bound_both (fun i => (hg i).shift b) ?_
  intro z hz
  obtain ⟨i,he⟩ := hcover _ (shiftDirection_ne hz b)
  exact ⟨i,he.shift hw⟩

end
end StructureCompetition.PencilSelection
