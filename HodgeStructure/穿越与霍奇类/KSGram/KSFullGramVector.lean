import KSFullGramNegative

namespace KSGram
open KSFull NineTable Finset
open scoped Matrix
noncomputable section

abbrev V6 := Fin 6 → ℝ

def vdot (u v : V6) := ∑ i, u i * v i

def negVec (u : V6) := ∑ i, u i • S i

structure Ortho (u v : V6) : Prop where
  first : vdot u u = 1
  second : vdot v v = 1
  cross : vdot u v = 0

theorem vSymm (u v : V6) : vdot u v = vdot v u :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem antiHeads (i j : Fin 6) :
    S i * S j + S j * S i =
       if j = i then (-2:ℝ) • (1:M ℝ) else 0 := by
  by_cases h : j = i
  · subst j
    rw [(negAxis i).skew.2,ite_eq_left rfl,neg_smul,two_smul,neg_add]
  rw [negAnti i j (Ne.symm h),ite_eq_right h,neg_add_cancel]

theorem antiHead (i : Fin 6) (v : V6) :
    S i * negVec v + negVec v * S i = (-2*v i) • (1:M ℝ) := by
  rw [negVec,mul_sum,sum_mul,←sum_add_distrib]
  simp only [mul_smul_comm,smul_mul_assoc,←smul_add,antiHeads,
     smul_ite,smul_zero,sum_ite_eq',mem_univ,ite_true,smul_smul]
  rw [mul_comm]

theorem antiVectors (u v : V6) :
    negVec u * negVec v + negVec v * negVec u = (-2*vdot u v) • (1:M ℝ) := by
  rw [show negVec u = ∑ i, u i • S i by rfl,sum_mul,mul_sum,←sum_add_distrib]
  simp only [smul_mul_assoc,mul_smul_comm,←smul_add,antiHead,smul_smul,vdot,mul_sum,sum_smul]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ring

theorem vecCommutes (u : V6) : (negVec u)ᵀ = -negVec u ∧
    negVec u*A=A*negVec u ∧ negVec u*B=B*negVec u ∧ negVec u*D=-(D*negVec u) := by
  simp only [negVec,Matrix.transpose_sum,Matrix.transpose_smul,fun i => (negAxis i).skew.1,
    smul_neg,sum_neg_distrib,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,
    fun i => (negAxis i).a,fun i => (negAxis i).b,fun i => (negAxis i).d,and_self]

theorem vecNegative {u : V6} (h : vdot u u = 1) : Negative A B D (negVec u) := by
  obtain ⟨z,a,b,d⟩ := vecCommutes u
  refine ⟨⟨z,?_⟩,a,b,d⟩
  have e := antiVectors u u
  rw [h,mul_one,neg_smul,←smul_neg,←two_smul ℝ] at e
  exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) e

theorem vecAnti {u v : V6} (h : vdot u v = 0) :
    negVec v * negVec u = -(negVec u * negVec v) := by
  have e := antiVectors u v
  rw [h,mul_zero,zero_smul] at e
  exact eq_neg_of_add_eq_zero_right e

theorem Ortho.window {u v : V6} (o : Ortho u v) : Window A B D (negVec u) (negVec v) :=
  ⟨quat,sympLength quat.d,vecNegative o.first,vecNegative o.second,vecAnti o.cross⟩

end
end KSGram
