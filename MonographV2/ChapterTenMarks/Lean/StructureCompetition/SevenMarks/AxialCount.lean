module

public import StructureCompetition.SevenMarks.Weight

/-!
# All markings in a finite identity case

SEVEN-MARK-BOUND-CHECK.md §2. The two roots of the first row carry
weight at most two. Away from them an axial marking must have B=0
and is unique. Count with the polynomial p²e of degree at most five.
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

theorem Curve.listed.axial_unique (h : y.valid) (hs : y.listed S)
    (hi : y.identical) (hf : y.positions.Finite) (hp : 0 < y.atRow t 0) :
    (layer S (some t)).card ≤ 1 := by
  have hz := Curve.only_zeros h hi hf
  have he (z : Quad) (hm : y.atRow t = Q y.axes z) : z.b = 0 := by
    have hu := (axial_needed h.1 hp (by rw [← y.evaluate,hz.1,eval_zero])
      (by rw [← y.evaluate,hz.2,eval_zero]) hm).1
    have hv := (Curve.axial_root h hi hf ⟨z,hm⟩).resolve_left
      (by rw [IsRoot,y.evaluate];exact hp.ne')
    rw [IsRoot,y.evaluate] at hv
    rw [axial,hv,neg_zero,zero_div] at hu
    exact sq_eq_zero_iff.mp hu.symm
  apply Finset.card_le_one.mpr
  intro m hm n hn
  have ha := hs.atPoint hm
  have hb := hs.atPoint hn
  refine Prod.ext ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm) ?_
  exact positive_sign h.1 hp ha.1 ha.2 hb.1 hb.2 (by rw [he _ ha.1,he _ hb.1])

theorem Curve.listed.six (h : y.valid) (hs : y.listed S)
    (hi : y.identical) (hf : y.positions.Finite) : S.card ≤ 6 := by
  let p := (y.row 0)^2*y.row 5
  have hn : p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Curve.monic h).1.ne_zero) (Curve.last_nonzero h hi hf)
  have hm (t : ℝ) : (layer S (some t)).card ≤ rootMultiplicity t p := by
    rcases (layer S (some t)).eq_empty_or_nonempty with he|he
    · simp [he]
    rcases (hs.nonneg he).eq_or_lt with hp|hp
    · have hd : X-C t ∣ y.row 0 :=
        dvd_iff_isRoot.mpr (by rw [IsRoot,y.evaluate,← hp])
      exact (hs.bound h t).trans ((le_rootMultiplicity_iff hn).mpr
        (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _))
    have hv := (Curve.axial_root h hi hf (hs.present he)).resolve_left
      (by rw [IsRoot,y.evaluate];exact hp.ne')
    apply (hs.axial_unique h hi hf hp).trans
    apply (rootMultiplicity_pos hn).mpr
    rw [IsRoot] at hv
    unfold p
    rw [IsRoot,eval_mul,hv,mul_zero]
  have hd : p.natDegree ≤ 5 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow,(Curve.monic h).2]
    have := Curve.axial_degree h hi hf
    omega
  exact (weighted_layers p hm).trans ((Nat.add_le_add hs.infty hd).trans (by decide))

end
end StructureCompetition.SevenMarks
