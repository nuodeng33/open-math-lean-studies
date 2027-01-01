import ReesRepair

namespace KSRees

variable {ι R : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A projector cuts the matrix down to an actual square-zero representative. -/
theorem cut (A P : Matrix ι ι R) (hp : P*P=P) : (P*A*(1-P))^2=0 := by
  have h : (1-P)*P = 0 := by rw [sub_mul,one_mul,hp,sub_self]
  simp only [pow_two,mul_assoc]
  rw [← mul_assoc (1-P) P,h,zero_mul,mul_zero,mul_zero]

theorem cut_lift (w : R) (A P B C : Matrix ι ι R) (h : ℕ) (hp : P*P=P)
    (hl : (1-P)*A = w^h • B) (hr : A*P = w^h • C) :
    (A+w^h • (-(B+P*C)))^2=0 := by
  have eq : A+w^h • (-(B+P*C))=P*A*(1-P) := by
    rw [smul_neg,smul_add,← Matrix.mul_smul,←hr,←hl,
        sub_mul,one_mul,mul_sub,mul_one, mul_assoc]
    rw [← sub_eq_add_neg, ← sub_sub,sub_sub_cancel]
  rw [eq,cut A P hp]

theorem smith_criterion (w : R) (A P B L J : Matrix ι ι R) (h : ℕ)
    (hp : P*P=P) (hl : (1-P)*A = w^(h+1) • B)
    (hi : A*L = w^h • P) (he : A^2 = w^(2*h+1) • J)
    (hc : ∀ x : R, w^h*x=0 → ∃ y, x = w^(h+1)*y) :
    ∃ D : Matrix ι ι R, (A+w^(h+1) • D)^2=0 := by
  let T:=A*P - w^(h+1) • (J*L)
  have ht : w^h • T = 0 := by
    rw [show T=A*P - w^(h+1) • (J*L) from rfl, smul_sub,
        ← Matrix.mul_smul,← hi, ← mul_assoc, ← pow_two,he, Matrix.smul_mul,
        ← mul_smul, ← pow_add, show h+(h+1)=2*h+1 by omega,sub_self]
  have ent (i j : ι) : ∃ y : R, T i j = w^(h+1)*y := by
    apply hc
    exact congrArg (fun M : Matrix ι ι R => M i j) ht
  choose Y hY using ent
  have hY' : T=w^(h+1) • (Matrix.of Y) := by
    ext i j
    exact hY i j
  have hr : A*P=w^(h+1) • (Matrix.of Y+J*L) := by
    rw [smul_add,←hY']
    exact (sub_add_cancel _ _).symm
  exact ⟨_, cut_lift w A P B _ _ hp hl hr⟩

end KSRees