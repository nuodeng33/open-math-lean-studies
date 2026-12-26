import Prop47FrameCore
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section
set_option maxRecDepth 1400

/-- Sup-norm estimate for the actual 33-coordinate projector matrices. -/
lemma prop47_matVec_bound (P:Mat33) (x:E32) : ‖matVec33 P x‖≤33*‖P‖*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  unfold matVec33
  calc
    ‖∑ j:Fin 33,P k j*x j‖ ≤ ∑ j:Fin 33,‖P k j*x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j:Fin 33,‖P‖*‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm (P k) j).trans (norm_le_pi_norm P k))
        (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

private lemma prop47_scalar_zero_of_small {a b:ℝ} (ha:a<1/33) (hb:0≤b)
    (hbound:b≤33*a*b) : b=0 := by
  by_contra hn
  have hpos:0<b:=lt_of_le_of_ne hb (Ne.symm hn)
  have hfac:33*a<1:=by linarith only [ha]
  have hh:33*a*b<b:=by simpa only [one_mul] using mul_lt_mul_of_pos_right hfac hpos
  exact (not_lt_of_ge hbound) hh

/-- Moving the original actual projection less than 1/33 in matrix sup norm is
injective on the old image, so every old frame projects to an independent frame. -/
lemma prop47_closeProjector_inj {P Q:Mat33} (hclose:‖P-Q‖<1/33):
    InjOn (matVec33 Q) (Prop47FrameCore.subspaceOfProj P) := by
  intro x hx y hy he
  let d:=x-y
  have hd:matVec33 P d=d:=(Prop47FrameCore.mem_subspaceOfProj_iff _ _).mp (Submodule.sub_mem _ hx hy)
  have hdQ:matVec33 Q d=0:=by
    change Prop47FrameCore.matVec33Lin Q (x-y)=0
    rw [map_sub];exact sub_eq_zero.mpr he
  have hEq:matVec33 (P-Q) d=d:=by
    ext j
    simp only [matVec33,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    exact congrFun (show matVec33 P d-matVec33 Q d=d from by rw [hd,hdQ,sub_zero]) j
  have hnorm:=prop47_matVec_bound (P-Q) d
  rw [hEq] at hnorm
  let a : ℝ := ‖P-Q‖
  let b : ℝ := ‖d‖
  have ha:a<1/33:=hclose
  have hb:0≤b:=norm_nonneg d
  have hbound:b≤33*a*b:=hnorm
  have hz':b=0:=prop47_scalar_zero_of_small ha hb hbound
  have hz:‖d‖=0:=hz' 
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Actual single continuous Gram--Schmidt transport of a frame to a close
projector family: not a chosen trivialization or an assumed continuous lift. -/
theorem prop47_closeFrameStep {X:Type*} [TopologicalSpace X]
    (P Q:X→Mat33) (hQ:Continuous Q) (hQgr:∀ x,Q x∈Gr8)
    (hclose:∀ x,‖P x-Q x‖<1/33)
    (F:X→Fin 8→E32) (hF:Continuous F)
    (hfr:∀ x,IsFrame8 (F x)) (hproj:∀ x,projOfFrame (F x)=P x):
    ∃ G:X→Fin 8→E32,Continuous G ∧ (∀ x,IsFrame8 (G x)) ∧ (∀ x,projOfFrame (G x)=Q x) := by
  let H:X→Fin 8→E32:=fun x i=>matVec33 (Q x) (F x i)
  have hH:Continuous H:=by
    refine continuous_pi fun i=>continuous_pi fun j=>?_
    unfold H matVec33
    apply continuous_finsetSum
    intro k _
    exact (((continuous_apply k).comp ((continuous_apply j).comp hQ)).mul
      ((continuous_apply k).comp ((continuous_apply i).comp hF)))
  have hli (x:X):LinearIndependent ℝ (H x):=by
    have hij:InjOn (Prop47FrameCore.matVec33Lin (Q x)) (Submodule.span ℝ (range (F x))) := by
      rw [←Prop47FrameCore.subspaceOfProj_projOfFrame (hfr x),hproj x]
      change InjOn (matVec33 (Q x)) (Prop47FrameCore.subspaceOfProj (P x))
      exact prop47_closeProjector_inj (P:=P x) (Q:=Q x) (hclose x)
    exact ((Prop47FrameCore.matVec33Lin (Q x)).linearIndependent_iff_of_injOn hij).mpr (Prop47FrameCore.isFrame8_linearIndependent (hfr x))
  let G:X→Fin 8→E32:=fun x=>gramSchmidt8 (H x)
  have hc:Continuous G:=continuousOn_univ.mp
    ((contOn_gramSchmidt8 (S:=range H) (by rintro _ ⟨x,rfl⟩;exact hli x)).comp
      hH.continuousOn (fun x _=>⟨x,rfl⟩))
  refine ⟨G,hc,fun x=>(Prop47FrameCore.span_gramSchmidt8 (hli x)).1,fun x=>?_⟩
  have hfix (i:Fin 8):matVec33 (Q x) (H x i)=H x i:=by
    unfold H
    rw [←Prop47FrameCore.matVec33_matMul33,(Prop47FrameCore.mem_Gr8_symm_idem (hQgr x)).2]
  exact (Prop47FrameCore.eq_projOfFrame_gramSchmidt8_of_fixes (hQgr x) (hli x) hfix).2.symm

#print axioms prop47_closeFrameStep
end
end MultiplicationBudget.DropUnion
