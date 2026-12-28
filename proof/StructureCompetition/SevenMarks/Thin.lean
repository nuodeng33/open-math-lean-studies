module

public import StructureCompetition.SevenMarks.Axial

/-!
# Nonzero last row and the only possible isolated axial positions

SEVEN-MARK-BOUND-CHECK.md §2. If the two middle rows vanish
identically and the three tests are identities, strict positivity of
both square entries gives an interval of actual positions.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {y : Curve} {t : ℝ}

theorem Curve.axial_marked (h : y.valid) (hi : y.identical)
    (hz : y.row 1 = 0 ∧ y.row 2 = 0) (hp : 0 < y.atRow t 0)
    (he : 0 ≤ axial y.axes (y.atRow t)) : y.marked t := by
  obtain ⟨u,v,_⟩ := Curve.all_pass hi t
  exact ⟨_,axial_square h.1 hp (by rw [← y.evaluate,hz.1,eval_zero])
    (by rw [← y.evaluate,hz.2,eval_zero]) u v he⟩

theorem Curve.last_nonzero (h : y.valid) (hi : y.identical)
    (hf : y.positions.Finite) : y.row 5 ≠ 0 := by
  have hz := Curve.only_zeros h hi hf
  obtain ⟨u,hp,hu⟩ := ((Curve.positive_tail h).and
    (bounded_away (Curve.missing hf))).exists
  intro he
  exact hu (Curve.axial_marked h hi hz hp (by rw [axial,← y.evaluate,he];simp))

theorem Curve.axial_interval (h : y.valid) (hi : y.identical)
    (hz : y.row 1 = 0 ∧ y.row 2 = 0) (hp : 0 < y.atRow t 0)
    (he : 0 < axial y.axes (y.atRow t)) : y.positions.Infinite := by
  have hc : Continuous (fun x => y.atRow x 0) := by
    unfold atRow arcRows
    fun_prop
  have hd : Continuous (fun x => axial y.axes (y.atRow x)) := by
    unfold axial atRow arcRows
    fun_prop
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp
    (((hc.tendsto t).eventually_const_lt hp).and ((hd.tendsto t).eventually_const_lt he))
  have hs : Set.Ioo t (t+r) ⊆ {u | y.marked u} := by
    intro u hu
    have hu' := hh (y:=u) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hu.1)];linarith [hu.2])
    exact Curve.axial_marked h hi hz hu'.1 hu'.2.le
  intro hf
  exact (Set.Ioo_infinite (show t < t+r by linarith)) ((Curve.missing hf).subset hs)

theorem Curve.axial_root (h : y.valid) (hi : y.identical)
    (hf : y.positions.Finite) (ht : y.marked t) :
    (y.row 0).IsRoot t ∨ (y.row 5).IsRoot t := by
  have hz := Curve.only_zeros h hi hf
  obtain ⟨w,hw⟩ := ht
  rw [IsRoot,IsRoot,Curve.evaluate,Curve.evaluate]
  by_cases hp : y.atRow t 0 = 0
  · exact Or.inl hp
  have he : 0 < y.atRow t 0 := lt_of_le_of_ne
    (by rw [hw,six_Q];simp [sq_nonneg]) (Ne.symm hp)
  have ha := (axial_needed h.1 he (by rw [← y.evaluate,hz.1,eval_zero])
    (by rw [← y.evaluate,hz.2,eval_zero]) hw).1
  right
  by_contra h₅
  have hn : axial y.axes (y.atRow t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₅) h.1
  exact (Curve.axial_interval h hi hz he (lt_of_le_of_ne (ha.symm ▸ sq_nonneg w.b) hn.symm)) hf

end
end StructureCompetition.SevenMarks
