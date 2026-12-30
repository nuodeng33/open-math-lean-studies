import KSFullSeriesChain

namespace KSSeries
open KSUnary KSBar KSCap Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)

theorem covered (k : ℕ) {d : ℕ} {F : Array M N} (e : F k = 0) :
    total A (k+1) (internal A B d F) = total A k (internal A B d F) := by
  have z : internal A B d F k = 0 := by
    funext t
    apply AddMonoidHom.ext
    intro x
    simp [internal,e,derive]
  rw [total,sum_range_succ,z,map_zero,add_zero]
  rfl

theorem represents (k : ℕ) {d : ℕ} {F : Array M N}
    (h : valid A B d F) (e : F k=0) :
    B.D.comp (total A k F) - neg d • (total A k F).comp A.D =
      total A (k+1) (diff A B d F) := by
  apply AddMonoidHom.ext
  intro x
  rw [diff,totalAdd,covered A B k e,AddMonoidHom.add_apply,
    flat,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,evaluated,evaluated,evaluated,map_sum,smul_sum,
    ←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun p _ => component A B h p x

theorem closed (k : ℕ) {F : Array M N}
    (h : valid A B 1 F) (e : F k=0) (z : diff A B 1 F=0) (x : KSBar.Group M) :
    B.D (total A k F x) + total A k F (A.D x) = 0 := by
  have q := represents A B k h e
  rw [z,totalZero,show neg 1 = -1 by rfl,neg_one_smul,sub_neg_eq_add] at q
  exact DFunLike.congr_fun q x

theorem homotopy (k : ℕ) {H : Array M N}
    (h : valid A B 1 H) (e : H k=0) {F G : Array M N} (z : diff A B 1 H=F-G)
    (x : KSBar.Group M) :
    B.D (total A k H x) + total A k H (A.D x) = total A (k+1) F x - total A (k+1) G x := by
  have q := represents A B k h e
  rw [z,totalSub,show neg 1 = -1 by rfl,neg_one_smul,sub_neg_eq_add] at q
  exact DFunLike.congr_fun q x

end
end KSSeries