import KSFinalLieAxes

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


theorem double_bracket (W x Z : QMat) (r : ℚ)
    (hr : x*x=r • (1:QMat)) (hw : br W x=(2:ℚ) • (Z*x)) (hz : x*Z = -(Z*x)) :
    br x (br x W) = (4*r) • Z := by
  have hh : br x W = -br W x := by rw [br,br,neg_sub]
  rw [hh,hw,br,mul_neg,mul_smul_comm,neg_mul,smul_mul_assoc,← mul_assoc x,hz,
    neg_mul,mul_assoc,hr,mul_smul_comm,mul_one]
  module

variable (hd : 0<d) (p : Parameters d) (R : Submodule ℚ QMat)
    (hr : closed R) (hc : containsParts p R)
include hd hr hc

theorem sum_blocks (i : Fin 3) : block p i.succ + block p 0 ∈ R := by
  let X := leftAxis d i
  have hm : block p i.succ * X = -(X*block p i.succ) := by
    change _ * col d i.succ 0 = -(col d i.succ 0 * _)
    rw [block,smul_mul_assoc,mul_smul_comm,col_first _ _ (Fin.succ_ne_zero i),smul_neg]
  have hn : block p 0 * X = -(X*block p 0) := by
    change _ * col d i.succ 0 = -(col d i.succ 0 * _)
    rw [block,smul_mul_assoc,mul_smul_comm,col_last _ _ (Fin.succ_ne_zero i),smul_neg]
  have hX : X ∈ R := (axis_members hd p R hr hc i).1
  have hz : X*(block p i.succ+block p 0) = -((block p i.succ+block p 0)*X) := by
    rw [mul_add,add_mul,hm,hn,← neg_add,neg_neg]
  have hw : br (constantPart p) X = (2:ℚ) • ((block p i.succ+block p 0)*X) :=
    br_slot p i.succ 0 (Fin.succ_ne_zero _)
  have hh := hr X hX _ (hr X hX _ hc.1)
  rw [double_bracket _ _ _ _ (left_sq d i) hw hz] at hh
  have h1 : 0 < weight3 d i := by unfold weight3;split <;> positivity
  exact undo_scale R _ _ (mul_ne_zero (by norm_num : (4:ℚ)≠0) h1.ne') hh

theorem first_block : P d ∈ R := by
  have he := R.sub_mem (R.add_mem (R.add_mem (sum_blocks hd p R hr hc 0)
    (sum_blocks hd p R hr hc 1)) (sum_blocks hd p R hr hc 2)) hc.1
  have ht : constantPart p = block p 0 + (block p 1+(block p 2+block p 3)) := by
    rw [total,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    rfl
  rw [ht] at he
  have h0 : (2:ℚ) • block p 0 ∈ R := by
    change (block p 1 + block p 0 + (block p 2 + block p 0) +
      (block p 3 + block p 0) - (block p 0 + (block p 1+(block p 2+block p 3)))) ∈ R at he
    convert he using 1
    rw [two_smul]
    abel
  exact undo_scale R _ _ (mass_ne p 0) (undo_scale R _ _ (by norm_num : (2:ℚ)≠0) h0)

end Quartic
end
end KSFinal
