module

public import StructureCompetition.SevenMarks.Layers

/-!
# Repeated unordered markings give double roots on all three tests

SEVEN-MARK-BOUND-CHECK.md §1. Count multiplicity by divisibility
over the real polynomial ring, including at a zero first entry.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

open scoped Classical

variable {S : Finset Marking} {y : Curve} {t : ℝ}

theorem Curve.listed.present (hs : y.listed S) (hm : (layer S (some t)).Nonempty) :
    y.marked t := by
  obtain ⟨m,hm⟩ := hm
  exact ⟨m.2,(hs.atPoint hm).1⟩

theorem Curve.listed.nonneg (hs : y.listed S) (hm : (layer S (some t)).Nonempty) :
    0 ≤ y.atRow t 0 := by
  obtain ⟨z,hz⟩ := hs.present hm
  rw [(square_first hz).1]
  exact sq_nonneg _

theorem Curve.listed.bound (h : y.valid) (hs : y.listed S) (t : ℝ) :
    (layer S (some t)).card ≤ 2 := by
  rcases (layer S (some t)).eq_empty_or_nonempty with he|he
  · simp [he]
  rcases (hs.nonneg he).eq_or_lt with hp|hp
  · exact hs.zero_bound hp.symm
  exact hs.positive_bound h hp

theorem Curve.listed.double (h : y.valid) (hs : y.listed S)
    (hd : 1 < (layer S (some t)).card) : fourZero y.axes (y.atRow t) := by
  obtain ⟨m,hm,n,hn,he⟩ := Finset.one_lt_card.mp hd
  have ha := hs.atPoint hm
  have hb := hs.atPoint hn
  rcases (hs.nonneg ⟨m,hm⟩).eq_or_lt with hp|hp
  · exact four_of_zero h.1 hp.symm ha.1
  exact positive_double h.1 hp ha.1 ha.2 hb.1 hb.2
    (fun e => he (Prod.ext ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm) e))

theorem Curve.double_root (h : fourZero y.axes (y.atRow t)) :
    (X-C t)^2 ∣ y.rA ∧ (X-C t)^2 ∣ y.rB ∧ (X-C t)^2 ∣ y.c₆ := by
  obtain ⟨ha,hb,hf,hg⟩ := h
  have hu : eval t y.d = D y.axes (y.atRow t) := by
    simp only [Curve.d,eval_mul,eval_sub,eval_C,Curve.evaluate,D,mul_assoc]
  have da : X-C t ∣ y.row 1 := dvd_iff_isRoot.mpr (by rw [IsRoot,Curve.evaluate,ha])
  have db : X-C t ∣ y.row 2 := dvd_iff_isRoot.mpr (by rw [IsRoot,Curve.evaluate,hb])
  have df : X-C t ∣ y.f := dvd_iff_isRoot.mpr (by
    simpa only [IsRoot,Curve.f,eval_add,eval_mul,eval_C,Curve.evaluate,hu,left] using hf)
  have dg : X-C t ∣ y.g := dvd_iff_isRoot.mpr (by
    simpa only [IsRoot,Curve.g,eval_add,eval_mul,eval_C,Curve.evaluate,hu,right] using hg)
  refine ⟨dvd_sub (pow_dvd_pow_of_dvd df 2) (dvd_mul_of_dvd_left
    (pow_dvd_pow_of_dvd da 2) _),dvd_sub (pow_dvd_pow_of_dvd dg 2)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd db 2) _),?_⟩
  rw [sq]
  exact dvd_sub (mul_dvd_mul da dg) (mul_dvd_mul db df)

end
end StructureCompetition.SevenMarks
