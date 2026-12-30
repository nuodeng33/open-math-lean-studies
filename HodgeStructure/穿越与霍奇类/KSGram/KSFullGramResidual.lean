import KSFullGramVector

namespace KSGram
open KSFull KSClifford NineTable Finset
open scoped Matrix
noncomputable section

def residual (u v : V6) (i : Fin 6) := S i - u i • negVec u - v i • negVec v

theorem coeff (u : V6) (a b : C) : negVec u a b = vdot u (fun i => S i a b) := by
  simp only [negVec,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vdot]

theorem residualD (u v : V6) (i : Fin 6) :
    residual u v i * D = -(D * residual u v i) := by
  simp only [residual,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,
    (vecCommutes u).2.2.2,(vecCommutes v).2.2.2,(negAxis i).d,smul_neg,neg_sub_neg,neg_sub]
  abel

namespace Ortho
variable {u v : V6} (o : Ortho u v)
include o

theorem pythagoras (x y : V6) :
    vdot (fun i => x i - u i * vdot u x - v i * vdot v x)
      (fun i => y i - u i * vdot u y - v i * vdot v y) =
     vdot x y - vdot u x * vdot u y - vdot v x * vdot v y := by
  have p (h : V6) :
      vdot h (fun i => y i - u i * vdot u y - v i * vdot v y) =
        vdot h y - vdot h u * vdot u y - vdot h v * vdot v y := by
    simp only [vdot,mul_sub,sum_sub_distrib,sum_mul,mul_assoc]
  have q (h : V6) :
      vdot h (fun i => x i - u i * vdot u x - v i * vdot v x) =
        vdot h x - vdot h u * vdot u x - vdot h v * vdot v x := by
    simp only [vdot,mul_sub,sum_sub_distrib,sum_mul,mul_assoc]
  rw [p,vSymm _ y,vSymm _ u,vSymm _ v,q,q,q,vSymm y x,vSymm y u,vSymm y v,vSymm v u,
     o.first,o.second,o.cross]
  ring

theorem residualCov (a b c d : C) :
    (∑ i, residual u v i a b * residual u v i c d) =
      (∑ i, S i a b * S i c d) - negVec u a b * negVec u c d - negVec v a b * negVec v c d := by
  simp only [residual,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,coeff]
  exact o.pythagoras (fun i => S i a b) (fun i => S i c d)

theorem residualMass (a b c d : C) :
    (∑ i, sq4 (residual u v i) a b c d) =
     (∑ i, sq4 (S i) a b c d) - sq4 (negVec u) a b c d - sq4 (negVec v) a b c d := by
  simp only [sq4,sum_add_distrib,sum_sub_distrib,o.residualCov]
  ring

theorem residualShared (i : Fin 6) : shared A B (negVec u) (negVec v) (residual u v i) := by
  have k := o.window
  obtain ⟨s,a,b,_⟩ := negAxis i
  have t (w : V6) (T : M ℝ) (p : T = negVec w)
      (e : vdot u w * u i + vdot v w * v i = w i) :
      T * residual u v i = -(residual u v i * T) := by
    subst T
    apply eq_neg_of_add_eq_zero_right
    rw [residual,sub_mul,sub_mul,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,
       smul_mul_assoc,smul_mul_assoc]
    calc
      _ = (S i * negVec w + negVec w * S i) -
          u i • (negVec u * negVec w + negVec w * negVec u) -
          v i • (negVec v * negVec w + negVec w * negVec v) := by module
      _ = 0 := by rw [antiHead,antiVectors,antiVectors,←e]; module
  refine ⟨?_,?_,?_,t u _ rfl ?_,t v _ rfl ?_⟩
  · simp only [residual,Matrix.transpose_sub,Matrix.transpose_smul,s.1,k.k.skew.1,k.l.skew.1,
      smul_neg,neg_sub,neg_sub_neg]
    abel
  · simp only [residual,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,a,k.k.a,k.l.a]
  · simp only [residual,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,b,k.k.b,k.l.b]
  · rw [vSymm v u,o.cross,o.first,one_mul,zero_mul,add_zero]
  rw [o.cross,o.second,one_mul,zero_mul,zero_add]

end Ortho
end
end KSGram
