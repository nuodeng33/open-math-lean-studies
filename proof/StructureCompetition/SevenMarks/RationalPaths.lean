module

public import StructureCompetition.SevenMarks.Moving

/-!
# Local continuation on either rational recovery chart

SEVEN-MARK-BOUND-CHECK.md §2. At positive p only a neighborhood is
needed. In each of the two rational charts the positive top arm fixes
the ordered root, even if D itself vanishes.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {y : Curve} {t : ℝ} {z : Quad} {g : ℝ → ℝ}

theorem Curve.recovery_path (hp : 0 < y.atRow t 0) (hg : DifferentiableAt ℝ g t) :
    PathAt (fun x => recover (y.atRow x) (g x)) t := by
  have ha := (y.variation t 0).differentiableAt.sqrt hp.ne'
  have hc := (y.variation t 1).differentiableAt
  have hd := (y.variation t 2).differentiableAt
  have he := Real.sqrt_pos.mpr hp
  have hf : 2*√(y.atRow t 0) ≠ 0 := by positivity
  exact ⟨ha,hg.div ha he.ne',hc.div (ha.const_mul 2) hf,hd.div (ha.const_mul 2) hf⟩

theorem Curve.recovery_kernel (h : y.valid) (hp : 0 < y.atRow t 0)
    (hz : y.atRow t = Q y.axes z) (ho : oriented z)
    (hn : y.atRow t 1 ≠ 0 ∨ y.atRow t 2 ≠ 0)
    (hg : DifferentiableAt ℝ g t)
    (he : ∀ᶠ x in 𝓝 t, y.atRow x = Q y.axes (recover (y.atRow x) (g x))) :
    ¬ rigid y.axes z (y.velocity t) := by
  have hu : oriented (recover (y.atRow t) (g t)) := .inl (Real.sqrt_pos.mpr hp)
  have hq : z = recover (y.atRow t) (g t) := by
    by_contra bad
    have e := positive_double h.1 hp hz ho he.self_of_nhds hu bad
    exact hn.elim (fun hc => hc e.1) (fun hc => hc e.2.1)
  rw [hq]
  exact Curve.not_rigid (Curve.recovery_path hp hg) he

theorem Curve.ratio_zero (h : y.valid) (hi : y.identical)
    (hz : y.atRow t = Q y.axes z) (ho : oriented z)
    (hr : rigid y.axes z (y.velocity t)) :
    y.atRow t 1 = 0 ∧ y.atRow t 2 = 0 := by
  by_cases hp : y.atRow t 0 = 0
  · have e := four_of_zero h.1 hp hz
    exact ⟨e.1,e.2.1⟩
  have h₀ : 0 < y.atRow t 0 :=
    lt_of_le_of_ne (by rw [(square_first hz).1];exact sq_nonneg _) (Ne.symm hp)
  have hc (i : Fin 6) := (y.variation t i).differentiableAt
  have hd : DifferentiableAt ℝ (fun x => D y.axes (y.atRow x)) t := by
    unfold D
    exact ((hc 1 |>.mul (hc 2)).sub (((hc 0).const_mul 2).mul (hc 5))).const_mul _
  constructor
  · by_contra hn
    apply Curve.recovery_kernel (g:=fun x => left y.axes (y.atRow x)/y.atRow x 1)
      h h₀ hz ho (.inl hn) _ _ hr
    · exact (((hc 0).mul (hc 3)).add (hd.const_mul _)).div (hc 1) hn
    filter_upwards [Curve.positive_near h₀,Curve.nonzero_near hn] with x h₁ h₂
    exact recover_left h.1 h₁ h₂ (Curve.all_pass hi x).1 (Curve.all_pass hi x).2.2
  by_contra hn
  apply Curve.recovery_kernel (g:=fun x => right y.axes (y.atRow x)/y.atRow x 2)
    h h₀ hz ho (.inr hn) _ _ hr
  · exact (((hc 0).mul (hc 4)).add (hd.const_mul _)).div (hc 2) hn
  filter_upwards [Curve.positive_near h₀,Curve.nonzero_near hn] with x h₁ h₂
  exact recover_right h.1 h₁ h₂ (Curve.all_pass hi x).2.1 (Curve.all_pass hi x).2.2

end
end StructureCompetition.SevenMarks
