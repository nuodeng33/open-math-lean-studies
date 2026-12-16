import ParitySameSignAnchor

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Finset Filter SingleTail
open scoped Topology
attribute [local irreducible] live
set_option maxHeartbeats 800000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {A B : Finset Site} {j : ℕ}

def transverseAxis (A : Finset Site) (t : Site) : Hidden :=
  label t • (commonTangent A t -
    (size (commonTangent A t)/normal A t) • headVec t)

theorem Aligned.normal_ne (h : Aligned η Y U t A B j) : normal A t ≠ 0 := by
  rcases h.side with ⟨_,_,hp⟩|⟨_,_,hn⟩
  · exact right_ne_zero_of_mul hp.ne'
  · exact right_ne_zero_of_mul hn.ne

theorem Aligned.axis_A (h : Aligned η Y U t A B j) :
    dot (transverseAxis A t) (gradient0 A)=0 := by
  unfold transverseAxis
  rw [dot_smul_left,dot_sub_left,dot_smul_left,tangent_dot_value,
    dot_swap (headVec t) _,dot_grad,div_mul_cancel₀ _ h.normal_ne,sub_self,mul_zero]

theorem Aligned.axis_B (h : Aligned η Y U t A B j) (hN : commonTangent A t ≠ 0) :
    label t*dot (transverseAxis A t) (gradient0 B)<0 := by
  have hsz : 0 < size (commonTangent A t) := size_positive hN
  have hx : 0 < size (headVec t) := size_positive (headVec_ne_zero t)
  have hw := half_pos (weight_pos input.2.2.1 input.2.2.2.1.le t)
  have hAxis : dot (transverseAxis A t) (headVec t) =
      -(label t * (size (commonTangent A t) / normal A t)*size (headVec t)) := by
    unfold transverseAxis
    rw [dot_smul_left,dot_sub_left,tangent_orthogonal,dot_smul_left,dot_size]
    ring
  have hc : label t*coeff0 t=weight eps t/2 := by
    unfold coeff0
    linear_combination weight eps t/2 * label_sq t
  have hr : label t * (size (commonTangent A t) / normal A t) =
      size (commonTangent A t)/(label t*normal A t) := by
    have hσ : label t≠0 := by
      apply abs_pos.mp;rw [abs_label];norm_num
    calc
      _ = (label t)^2*size (commonTangent A t)/(label t*normal A t) := by
        field_simp [h.normal_ne,hσ] <;> ring
      _ = _ := by rw [label_sq,one_mul]
  rcases h.side with ⟨ha,hb,hs⟩ | ⟨ha,hb,hs⟩
  · have hB : gradient0 B = gradient0 A + coeff0 t • headVec t := by rw [ha,hb,insert_grad h.off]
    rw [hB,dot_add_right,h.axis_A,zero_add,dot_smul_right,←mul_assoc,hc,hAxis,hr]
    exact mul_neg_of_pos_of_neg hw (neg_neg_of_pos (mul_pos (div_pos hsz hs) hx))
  · have hB : gradient0 B = gradient0 A - coeff0 t • headVec t := by
      rw [ha,hb,insert_grad h.off,add_sub_cancel_right]
    rw [hB,dot_sub_right,h.axis_A,zero_sub,dot_smul_right,mul_neg,←mul_assoc,hc,hAxis,hr]
    exact neg_neg_of_pos (mul_pos hw (neg_pos.mpr (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hsz hs) hx)))

theorem Aligned.axis_U (h : Aligned η Y U t A B j) :
    dot (transverseAxis A t) U = 0 := by
  have hA := gradient_radial h.admissible.1 h.hb
  unfold transverseAxis commonTangent
  rw [dot_smul_left,dot_sub_left,dot_sub_left,dot_smul_left,dot_smul_left,dot_head_gate,h.ht,
    mul_zero,mul_zero,hA,sub_zero,sub_zero,mul_zero]

theorem Aligned.axis_above (h : Aligned η Y U t A B j) {V : State}
    (hV : live L (u V)=A) :
    label t*grad0 V ≤ dot (transverseAxis A t) (u V-U) := by
  have hs := sq_nonneg (size (commonTangent A t))
  have hb : 0 ≤ size (commonTangent A t) := by unfold size; positivity
  have hx : 0 < size (headVec t) := size_positive (headVec_ne_zero t)
  have hq : label t*(dot (gradient0 A) (headVec t)/size (headVec t)) =
      (label t*normal A t)/size (headVec t) := by rw [dot_grad,mul_div_assoc]
  have hr : label t*(size (commonTangent A t)/normal A t) =
      size (commonTangent A t)/(label t*normal A t) := by
    have hσ : label t≠0 := by
      apply abs_pos.mp; rw [abs_label]; norm_num
    calc
      _ = (label t)^2*size (commonTangent A t)/(label t*normal A t) := by
        field_simp [h.normal_ne,hσ] <;> ring
      _ = _ := by rw [label_sq,one_mul]
  rw [dot_sub_right,h.axis_U,sub_zero,grad0_dot_live,hV]
  unfold transverseAxis commonTangent
  rw [dot_smul_left,dot_sub_left,dot_sub_left,dot_smul_left,dot_smul_left,dot_head_gate]
  have hForm :
      label t * (dot (gradient0 A) (u V) -
        dot (gradient0 A) (headVec t)/size (headVec t)*g (u V) t -
        (size (commonTangent A t)/normal A t)*g (u V) t) =
      label t*dot (gradient0 A) (u V) -
        (((label t*normal A t)/size (headVec t))+
          size (commonTangent A t)/(label t*normal A t))*g (u V) t := by
    linear_combination -(g (u V) t)*(hq+hr)
  change label t*dot (gradient0 A) (u V) ≤
      label t * (dot (gradient0 A) (u V) -
        dot (gradient0 A) (headVec t)/size (headVec t)*g (u V) t -
        (size (commonTangent A t)/normal A t)*g (u V) t)
  rw [hForm]
  have hp : (((label t*normal A t)/size (headVec t))+
      size (commonTangent A t)/(label t*normal A t))*g (u V) t ≤ 0 := by
    rcases h.side with ⟨ha,_,hsp⟩|⟨ha,_,hsn⟩
    · have hgn : g (u V) t ≤ 0 := by
        have htn : t ∉ live L (u V) := by rw [hV,ha]; exact h.off
        exact le_of_not_gt (fun hp => htn (mem_live.mpr hp))
      exact mul_nonpos_of_nonneg_of_nonpos
        (add_nonneg (div_pos hsp hx).le (div_nonneg hb hsp.le)) hgn
    · have hgp : 0 < g (u V) t := by rw [←mem_live,hV,ha]; exact mem_insert_self ..
      have hd : 0 < -(label t*normal A t) := neg_pos.mpr hsn
      have hD : size (commonTangent A t)/(label t*normal A t) ≤ 0 := by
        rw [←neg_neg (label t*normal A t),div_neg]
        exact neg_nonpos.mpr (div_nonneg hb hd.le)
      exact mul_nonpos_of_nonpos_of_nonneg
        (add_nonpos (div_neg_of_neg_of_pos hsn hx).le hD) hgp.le
  linarith only [hp]

#print axioms Aligned.axis_A
#print axioms Aligned.axis_B
#print axioms Aligned.axis_above
end MAIS.CoinLine.Parity.Sparse

