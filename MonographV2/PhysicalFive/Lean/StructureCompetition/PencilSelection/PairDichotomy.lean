module

public import StructureCompetition.PencilSelection.PairObstruction

/-!
# The exact zero locus of the two-output distance in a guarded plane

PAIR-OBSTRUCTION.md §§1–4 and PENCIL-SELECTION.md §1.
Whenever each element can be obtained along with the prefix,
a dependent pair modulo that prefix is attained simultaneously.
The converse under the four guards uses the whole-space exclusion.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open SharedReadout

variable {P : Prefix} {F G f g : ℝ[X]}

theorem Joint24.zero (h : Joint24 f g) : rho24 f g = 0 :=
  Metric.infDist_zero_of_mem (show (coefficients f,coefficients g) ∈ jointImage from
    ⟨f,g,h,rfl⟩)

theorem StandardPair.independent (hs : StandardPair F G) (P : Prefix) :
    IndependentMod P.V F G := by
  intro a b h
  have hd := bounded_V P _ h
  have ha := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 12 < 24))
  have hb := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 12 < 20))
  rw [mixPair,coeff_add,coeff_C_mul,coeff_C_mul,hs.topF,coeff_eq_zero_of_natDegree_lt
    (hs.deg2.trans_lt (by decide : 20 < 24)),mul_zero,add_zero,mul_one] at ha
  rw [mixPair,coeff_add,coeff_C_mul,coeff_C_mul,ha,zero_mul,zero_add,hs.topG,mul_one] at hb
  exact ⟨ha,hb⟩

theorem dependent_joint (hs : StandardPair F G) (hr : P.h ≠ 0)
    (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hx : f ∈ P.plane F G) (hy : g ∈ P.plane F G) (hi : ¬ IndependentMod P.V f g) :
    Joint24 f g := by
  have hb : bounded (P.plane F G) 24 :=
    bounded_augment (bounded_augment (bounded_mono (bounded_V P) (by decide))
      (hs.deg2.trans_le (by decide))) hs.deg1.le
  refine ⟨hb _ hx,hb _ hy,?_⟩
  unfold IndependentMod at hi
  push Not at hi
  obtain ⟨a,b,hm,hn⟩ := hi
  by_cases ha : a = 0
  · have h : b ≠ 0 := hn ha
    obtain ⟨S,hS,hv,ht⟩ := individually_six P hr hf hg hx
    rw [mixPair,ha,map_zero,zero_mul,zero_add] at hm
    exact ⟨S,hS,ht,hv (remove_scalar_mem h hm)⟩
  obtain ⟨S,hS,hv,ht⟩ := individually_six P hr hf hg hy
  have hz : C a*f ∈ S := by
    simpa only [mixPair,add_sub_cancel_right] using S.sub_mem (hv hm) (mul_C_mem b ht)
  exact ⟨S,hS,remove_scalar_mem ha hz,ht⟩

theorem pair_dichotomy (hs : StandardPair F G) (hr : P.h ≠ 0)
    (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (h : PairGuards F G) (hw : image (P.plane F G) ∉ grass (programs 6))
    (hx : f ∈ P.plane F G) (hy : g ∈ P.plane F G) :
    (0 < rho24 f g ↔ IndependentMod P.V f g) ∧
    (rho24 f g = 0 ↔ Joint24 f g) := by
  constructor
  · refine ⟨fun hp => ?_,pair_obstruction hs hf hg h hw hx hy⟩
    by_contra hi
    exact hp.ne' (dependent_joint hs hr hf hg hx hy hi).zero
  refine ⟨fun hz => dependent_joint hs hr hf hg hx hy ?_,Joint24.zero⟩
  intro hi
  exact (pair_obstruction hs hf hg h hw hx hy hi).ne' hz

end
end StructureCompetition.PencilSelection
