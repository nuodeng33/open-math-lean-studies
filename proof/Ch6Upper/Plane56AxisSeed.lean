module
public import Ch6Upper.Plane56AxisScale
public import Ch6Upper.Plane56AxisAccess

@[expose] public section
namespace Ch6Upper.Plane56.Axis
open Polynomial StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection Submodule
open scoped Polynomial
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000
open MF25.ChapterSix.UpperComplete
open Ch6Upper.Plane56.ThinError
open MultiplicationBudget.DropUnion

/-! Restore the three omitted low coefficients, undo affine centering,
then recover an actual degree-56 output. -/

abbrev AxisSeed : Prop :=
 ∀ t : Fin 55 → ℝ, (∀i, |t i-axisD.coeff i.val| ≤ 1/2^92) →
 ∃ V q, Program initial 8 V ∧ (1:ℝ[X])∈V ∧ (X:ℝ[X])∈V ∧ (X:ℝ[X])^2∈V ∧
 q∈V ∧ q.natDegree ≤ 56 ∧ q.coeff 56=1 ∧ q.coeff 55=0 ∧ ∀i, q.coeff i.val=t i
theorem axisCentered_degree (x:BoundarySpace) : (axisCentered x).natDegree ≤ 56:=by
 rw [axisCentered,natDegree_taylor]
 exact make_height _
theorem axisD_head : axisD.coeff 56=1 ∧ axisD.coeff 55=0:=by
 rw [←axisRef_center,axisRef_pol]
 simp only [map_add,taylor_X_pow,taylor_mul,taylor_C,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
 norm_num
theorem axisCentered_heads (x:BoundarySpace) (ha:x 56≠0) (hb:x 55≠0):
 (axisCentered x).coeff 56=1 ∧ (axisCentered x).coeff 55=0:=by
 have z (j:ℕ) (hj:55 ≤ j):
   (axisCentered x).coeff j-axisD.coeff j=0:=by
   rw [axisCentered_coeff]
   apply Finset.sum_eq_zero
   intro i _
   by_cases hi:i.val < j
   · rw [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,mul_zero,mul_zero]
   · have e:axisScale x i=axisRef i:=by
       rcases (by omega : i.val=55 ∨ i.val=56) with h55|h56
       · have ie:i=55:=Fin.ext h55
         subst i
         exact (axisScale_head x ha hb).2
       · have ie:i=56:=Fin.ext h56
         subst i
         exact (axisScale_head x ha hb).1
     rw [e,sub_self,zero_mul]
 exact ⟨(sub_eq_zero.mp (z 56 (by decide))).trans axisD_head.1,
   (sub_eq_zero.mp (z 55 (by decide))).trans axisD_head.2⟩
theorem axis_seed_readout (S : AxisSeed) (x:BoundarySpace) (ha:x 56≠0) (hb:x 55≠0)
 (h:∀i:Fin 57,3 ≤ i.val → i.val ≤ 54 → |x i| * |x 56| ^(55-i.val) ≤ (1/2^132)*|x 55| ^(56-i.val)):
 ∃ V,Program initial 8 V ∧ axisCentered x∈V:=by
 let t : Fin 55 → ℝ:=fun i=>if i.val<3 then axisD.coeff i.val else (axisCentered x).coeff i.val
 have ht (i:Fin 55): |t i-axisD.coeff i.val| ≤ 1/2^92 := by
   unfold t
   split
   · rw [sub_self,abs_zero];positivity
   · exact axisCentered_close x ha hb h _ (by omega) (by omega)
 obtain ⟨V,q,hp,h1,hX,hX2,hq,dq,h56,h55,htq⟩:=S t ht
 let Q:=q+C ((axisCentered x).coeff 0-q.coeff 0)+
     C ((axisCentered x).coeff 1-q.coeff 1)*X+
     C ((axisCentered x).coeff 2-q.coeff 2)*X^2
 have qm:Q∈V:=by
   apply V.add_mem (V.add_mem (V.add_mem hq (constant_in h1 _)) (mul_C_mem _ hX))
   exact mul_C_mem _ hX2
 have eq:Q=axisCentered x:=by
   have cap:(axisCentered x).natDegree ≤ 56:=axisCentered_degree x
   ext j
   by_cases hj:j < 3
   · simp only [Q,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
     interval_cases j <;> norm_num
   · have e :(Q.coeff j)=q.coeff j:=by
       have j0:j≠0:=by omega
       have j1:j≠1:=by omega
       have j2:j≠2:=by omega
       simp only [Q,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
       simp [j0,j1,j2]
     rw [e]
     by_cases j54:j < 55
     · exact (htq ⟨j,j54⟩).trans (by simp [t,hj])
     by_cases j56:j ≤ 56
     · rcases (by omega : j=55 ∨ j=56) with rfl|rfl
       · exact h55.trans (axisCentered_heads x ha hb).2.symm
       · exact h56.trans (axisCentered_heads x ha hb).1.symm
     · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j),
         coeff_eq_zero_of_natDegree_lt (by omega : (axisCentered x).natDegree < j)]
 exact ⟨V,hp,eq ▸ qm⟩
theorem axis_undo_center (x:BoundarySpace) (ha:x 56≠0) (hb:x 55≠0):
 C (x 56/(axisR x)^56) * (axisCentered x).comp (C (axisR x)*X+C (3/112:ℝ)) =
 make (WithLp.ofLp x):=by
 let r := axisR x
 have hr:r≠0:=by unfold r axisR;exact div_ne_zero (mul_ne_zero (by norm_num) ha) (mul_ne_zero (by norm_num) hb)
 have e : (axisCentered x).comp (C r*X+C (3/112:ℝ))=(make (axisScale x)).comp (C r*X) := by
   change (taylor (-3/112:ℝ) (make (axisScale x))).comp (C r*X+C (3/112:ℝ))=_
   rw [taylor_apply,comp_assoc,add_comp,X_comp,C_comp,add_assoc,←map_add,show (3/112:ℝ)+(-3/112)=0 by norm_num,map_zero,add_zero]
 change C (x 56/r^56)*(axisCentered x).comp (C r*X+C (3/112:ℝ))=_
 rw [e]
 ext k
 rw [coeff_C_mul,comp_C_mul_X_coeff]
 by_cases hk:k < 57
 · let i:Fin 57:=⟨k,hk⟩
   change x 56/r^56*((make (axisScale x)).coeff i.val*r^i.val)=(make (WithLp.ofLp x)).coeff i.val
   rw [make_get,make_get]
   change x 56/r^56*(x i/x 56*r^(56-i.val)*r^i.val)=x i
   rw [mul_assoc (x i/x 56),←pow_add,show 56-i.val+i.val=56 by omega]
   field_simp [ha,hr]
 · rw [make_high _ (by omega),make_high _ (by omega),zero_mul,mul_zero]
def smallRatios (x : BoundarySpace) : Prop :=
  ∀ i:Fin 57, 3 ≤ i.val → i.val ≤ 54 →
    |x i| * |x 56| ^ (55-i.val) ≤ (1/2^132)*|x 55| ^ (56-i.val)

theorem boundary_input_of_axis_seed (S : AxisSeed) (x : BoundarySpace)
    (ha : x 56 ≠ 0) (hb : x 55 ≠ 0) (h : smallRatios x) :
    avoidDecode x ∈ full56 := by
 obtain ⟨V,hp,hq⟩:=axis_seed_readout S x ha hb h
 let r:=axisR x
 obtain ⟨W,hm,hW⟩:=physical_subst hp r (3/112)
 have htarget:make (WithLp.ofLp x)∈W:=by
   rw [←axis_undo_center x ha hb]
   exact mul_C_mem _ (hW _ hq)
 exact ⟨(make_get (WithLp.ofLp x) (56:Fin 57)).trans_ne ha,_,hm,htarget⟩
#print axioms axis_seed_readout
#print axioms boundary_input_of_axis_seed
end
end Ch6Upper.Plane56.Axis
