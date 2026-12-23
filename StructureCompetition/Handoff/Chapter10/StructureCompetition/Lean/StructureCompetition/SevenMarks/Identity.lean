module

public import StructureCompetition.SevenMarks.TestHeads
public import StructureCompetition.SevenMarks.RealSquare

/-!
# The first identity case forces infinitely many real positions

SEVEN-MARK-BOUND-CHECK.md §2. Where either middle entry is nonzero
one obtains AB directly by division. This covers a full positive tail
without requiring a global rational square root of the quartic D.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def Curve.identical (y : Curve) := y.rA = 0 ∧ y.rB = 0 ∧ y.c₆ = 0

variable {y : Curve}

theorem Curve.all_pass (h : y.identical) (t : ℝ) :
    Ra y.axes (y.atRow t) = 0 ∧ Rb y.axes (y.atRow t) = 0 ∧ C₆ y.axes (y.atRow t) = 0 := by
  obtain ⟨ha,hb,hc⟩ := y.tests t
  rw [← ha,← hb,← hc,h.1,h.2.1,h.2.2,eval_zero]
  exact ⟨rfl,rfl,rfl⟩

theorem Curve.positive_tail (h : y.valid) : ∀ᶠ t in atTop, 0 < y.atRow t 0 := by
  obtain ⟨hm,hd⟩ := Curve.monic h
  have hp : 0 < (y.row 0).degree := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    norm_num
  have he := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hp
    (by rw [hm.leadingCoeff];norm_num)
  simpa only [Curve.evaluate] using he.eventually_gt_atTop 0

theorem bounded_away {S : Set ℝ} (h : S.Finite) : ∀ᶠ t in atTop, t ∉ S := by
  obtain ⟨b,hb⟩ := h.bddAbove
  exact (eventually_gt_atTop b).mono fun _ ht hs => ht.not_ge (hb hs)

theorem Curve.missing (hf : y.positions.Finite) : {t | y.marked t}.Finite :=
  hf.preimage (f:=some) (Option.some_injective ℝ).injOn

theorem Curve.only_zeros (h : y.valid) (hi : y.identical) (hf : y.positions.Finite) :
    y.row 1 = 0 ∧ y.row 2 = 0 := by
  classical
  have hm := bounded_away (Curve.missing hf)
  constructor
  · by_contra ha
    have ht := bounded_away (y.row 1).roots.toFinset.finite_toSet
    obtain ⟨t,hp,hn,he⟩ := ((Curve.positive_tail h).and (hm.and ht)).exists
    have hu : y.atRow t 1 ≠ 0 := by
      rw [← Curve.evaluate]
      exact fun H => he (Multiset.mem_toFinset.mpr ((mem_roots ha).mpr H))
    exact hn ⟨_,recover_left h.1 hp hu (Curve.all_pass hi t).1 (Curve.all_pass hi t).2.2⟩
  by_contra hb
  have ht := bounded_away (y.row 2).roots.toFinset.finite_toSet
  obtain ⟨t,hp,hn,he⟩ := ((Curve.positive_tail h).and (hm.and ht)).exists
  have hu : y.atRow t 2 ≠ 0 := by
    rw [← Curve.evaluate]
    exact fun H => he (Multiset.mem_toFinset.mpr ((mem_roots hb).mpr H))
  exact hn ⟨_,recover_right h.1 hp hu (Curve.all_pass hi t).2.1 (Curve.all_pass hi t).2.2⟩

end
end StructureCompetition.SevenMarks
