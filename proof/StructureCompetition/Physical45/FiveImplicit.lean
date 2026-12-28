module
public import StructureCompetition.Physical45.FiveFrechet
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open RawPolynomial Marks45 Transition45 MvPolynomial Topology Filter
noncomputable section
theorem nonzero_regular {w : Cubic} {d : Ordered} (ha:ascending d)
  (hc : model 0 (forget d)=nil w) (hn : (Matrix.det (jac w d))≠0) :
  Marks45.Regular (model 0) (forget d) := by
 let x := pack d
 have ux : unpack x = d := unpack_pack d
 let F := clearedRows w ∘ unpack
 let D := fderiv ℝ F x
 have mat : LinearMap.toMatrix' D.toLinearMap = jac w d := by
   have H := packed_matrix (w:=w) (x:=x) (ux.symm ▸ ha)
   rwa [ux] at H
 have inj : Function.Injective D := by
   have hi := Matrix.mulVec_injective_of_det_ne_zero hn
   intro u v he
   apply hi
   rw [←mat, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
   change D u = D v
   exact he
 let e : Vec ≃L[ℝ] Vec := (D.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv
 have hf : DifferentiableAt ℝ F x :=
   (cleared_differentiable (w:=w) (ux.symm ▸ ha)).comp x coordinateEquiv.differentiableAt
 have ed : e.toContinuousLinearMap=D := by ext t; rfl
 have rr : Marks45.Regular F x := ⟨e,ed.symm ▸ hf.hasFDerivAt⟩
 have r0 := (regular_coordinates (clearedRows w) x).mpr rr
 rw [ux] at r0
 obtain ⟨E,hE⟩ := r0
 have hi : Function.Injective (fderiv ℝ (clearedRows w) d) := by rw [hE.fderiv];exact E.injective
 have horig := (cleared_injective_iff ha hc).mp hi
 let M := fderiv ℝ (model 0 ∘ Marks45.forget) d
 have dim : Module.finrank ℝ Ordered=Module.finrank ℝ Active := coordinates.finrank_eq.symm
 let W := (M.toLinearMap.linearEquivOfInjective horig dim).toContinuousLinearEquiv
 have hf' : DifferentiableAt ℝ (model 0 ∘ Marks45.forget) d :=
   ((fixed_table model model_smooth 0).differentiable (by simp)).differentiableAt.comp d
    ((forget_smooth ha).differentiableAt (by simp))
 apply (model_regular _ (forget_positive ha)).mpr
 rw [ordered_forget ha]
 have eq : W.toContinuousLinearMap=M := by apply ContinuousLinearMap.ext;intro t;exact LinearMap.linearEquivOfInjective_apply horig dim t
 exact ⟨W,eq.symm ▸ hf'.hasFDerivAt⟩

theorem physical_pair_branch {k p q : ℝ} (hk:k^3=alpha5) (hp:marks5 p=0) (hq:marks5 q=0) (hl:p<q)
 (hn:(Jreal k p q).det≠0) (v:Cubic) :
 let a:=unchart (pairChart k p q)
 ∃ s:ℝ→Normal, AnalyticAt ℝ s 0 ∧ Branch (system v) (nil fiveTarget) 0 a s := by
 let z := pairChart k p q
 have hz : 0<discriminant z := pair_positive hl
 have sol : model 0 z=nil fiveTarget := ((incidence_iff z fiveTarget).mp (pair_incidence hk hl hp hq)).2.2
 have rg : Marks45.Regular (model 0) z := nonzero_regular (d:=markRecord k p q) hl sol hn
 have gap := encode_positive hz
 have rb := (box_regular gap 0).mpr (by rwa [box_decode hz])
 have r2 : Marks45.Regular slice (unchart z) := by
   apply (ordered_regular (boxMap 0)).mpr
   change Marks45.Regular (boxMap 0) (arrange (rearrange (encodeBox z)))
   rw [arrange_rearrange];exact rb
 apply analytic_branch (system_smooth v).contDiffAt.analyticAt (regular_system r2)
 change model 0 (chart (unchart z)) - (0:ℝ) • nil v = nil fiveTarget
 rw [chart_unchart hz,zero_smul,sub_zero,sol]

#print axioms nonzero_regular
#print axioms physical_pair_branch
end
end StructureCompetition.Physical45.Radial.FiveReduction
