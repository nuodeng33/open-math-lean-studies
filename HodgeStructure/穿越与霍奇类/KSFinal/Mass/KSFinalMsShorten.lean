import KSFinalMsRelabel

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}


def atHead (a : I) (x : Tensors I (n+1)) : Tensors I n :=
  fun t => x (prep a t)

theorem head_move (i j a : I) (x : Tensors I (n+1)) (t : Index I n) :
    move i j x (prep a t) =
      (if a=i then x (prep j t) else 0)+move i j (atHead a x) t := by
  rw [move_sum,move_sum,Finset.sum_apply,Finset.sum_apply,Fin.sum_univ_succ]
  simp only [put,prep,Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,← Fin.cons_update,atHead]

theorem head_twice (i j a : I) (x : Tensors I (n+2)) (t : Index I n) :
    move i j x (prep a (prep a t)) =
      (if a=i then x (prep j (prep a t))+x (prep a (prep j t)) else 0)+
      move i j (atHead a (atHead a x)) t := by
  rw [head_move,head_move]
  by_cases h : a=i
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,add_assoc];rfl
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,zero_add]

omit [DecidableEq I] in
theorem first_sum (u : I→ℚ) (x : Tensors I (n+2)) :
    first u x=∑ a, u a • atHead a (atHead a x) := by
  funext t
  rw [Finset.sum_apply]
  rfl

theorem first_move (i j : I) (u : I→ℚ) (x : Tensors I (n+2)) (t : Index I n) :
    first u (move i j x) t =
      u i*(x (prep j (prep i t))+x (prep i (prep j t))) + move i j (first u x) t := by
  have he : move i j (first u x)=
      ∑ a, u a • move i j (atHead a (atHead a x)) := by
    change linearTensor (Matrix.single i j 1) (first u x)=_
    rw [first_sum,map_sum]
    simp only [map_smul];rfl
  rw [he,Finset.sum_apply,first]
  simp only [head_twice,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Pi.smul_apply,smul_eq_mul]

omit [DecidableEq I] in
theorem first_scale (u : I→ℚ) (x : Tensors I (n+2)) (c : ℚ) :
    first u (c • x)=c • first u x := by
  funext t
  simp only [first,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem first_fixed (u : I→ℚ) (hu : ∀ i, u i≠0)
    (x : Tensors I (n+2)) (h : fixed u x) : fixed u (first u x) := by
  intro i j
  funext t
  have he := first_move i j u x t
  rw [h i j,first_scale,Pi.smul_apply,smul_eq_mul,first_move] at he
  rw [Pi.smul_apply,smul_eq_mul]
  have ha : u i * (u j)⁻¹ * u j=u i := by rw [mul_assoc,inv_mul_cancel₀ (hu _),mul_one]
  rw [mul_add,← mul_assoc,ha,add_comm (x (prep i _))] at he
  exact (add_left_cancel he).symm

end Mass
end
end KSFinal
