import KSFullCapParity

namespace KSCap
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

theorem composed {p q u : ℕ} {F : Word → M →+ N} {G : Word → N →+ P}
    (h : order p F) (k : order q G) (t : homogeneous A B u F) :
    (cap B q G).comp (cap A p F) = cap A (p+q) (multiply u p q F G) := by
  apply determine
  intro n s x
  rw [AddMonoidHom.comp_apply,evaluate A h]
  by_cases e : p ≤ n
  · rw [ite_eq_left e,map_zsmul,evaluate B k,evaluate A (depends u h k)]
    by_cases a : p+q ≤ n
    · rw [ite_eq_left a,ite_eq_left (show q≤n-p by omega),
        advanceAdvance,show n-p-q=n-(p+q) by omega,
        commute A B t,gradeSum,map_zsmul,map_zsmul]
      simp only [multiply,AddMonoidHom.smul_apply,AddMonoidHom.comp_apply,
        map_zsmul,smul_smul]
      rw [productSign,mul_assoc]
    rw [ite_eq_right a,ite_eq_right (show ¬q≤n-p by omega),smul_zero]
  rw [ite_eq_right e,map_zero,zero A (depends u h k) (by omega)]

theorem top {F : Word → M →+ N} (h : order 0 F) (x : M) :
    augmentation (cap A 0 F (unit x)) = F 0 x := by
  rw [unit,effect A h 0,coefficient,one_smul,gradeZero,augment,ite_eq_left rfl]

theorem invisible {p : ℕ} {F : Word → M →+ N} (h : order (p+1) F) (x : M) :
    cap A (p+1) F (unit x) = 0 := zero A h (by omega) _ _

end
end KSCap