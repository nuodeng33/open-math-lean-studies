import KSFullDgSigns

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R A B C E : Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

theorem offset (a q : ℕ) : neg (a + 2*q) = neg a := by
  rw [two_mul,sum,sum q q,square,mul_one]

theorem balance (u v p q : ℕ) (x y : A) :
    neg (u+v) • neg ((u+p)*q) • (x + neg p • y) =
      neg ((u+p)*(q+1)) • neg v • y +
      neg (v+q) • neg ((u+(p+1))*q) • neg u • x := by
  simp only [smul_add,smul_smul,←sum]
  rw [add_comm,show (u+p)*(q+1)+v = (u+v)+((u+p)*q+p) by ring,
    show (v+q)+((u+(p+1))*q+u) = (u+v)+(u+p)*q+2*q by ring,offset]

theorem factor (p : ℕ) (F : Word → A) (s : Word) (t : ℤ) :
    delta p (fun w => t • F w) s = t • delta p F s := by
  rw [delta,delta,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem horizontalD {p : ℕ} {F : Word → (A →ₗ[R] B)} (h : order p F)
    (G : Word → (B →ₗ[R] C)) (u v q : ℕ) (s : Word) :
    neg (u+v) • delta (p+q) (graded u p q F G) s =
    graded u p (q+1) F (fun t => neg v • delta q G t) s +
    neg (v+q) • graded u (p+1) q (fun t => neg u • delta p F t) G s := by
  unfold graded
  rw [factor,leibniz (q:=q) _ h G,←show neg p = (-1:ℤ)^p from rfl,balance u v p q]
  simp only [cup,map_zsmul,AddMonoidHom.smul_apply]

end
end KSDg