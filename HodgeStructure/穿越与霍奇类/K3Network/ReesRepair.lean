import ReesBlocks

namespace KSRees

variable {ι R : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem corrected (w : R) (U D J : Matrix ι ι R) (s t : ℕ)
    (he : U^2 = w^(s+t) • J) :
    (U+w^s • D)^2 = w^s • (w^t • J + ((U*D+D*U)+ w^s • D^2)) := by
  rw [pow_two,add_mul,mul_add,mul_add,
    ← pow_two U,he,pow_add,mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, pow_two]
  simp only [smul_add, add_assoc]

theorem repair (w : R) (U D J : Matrix ι ι R) {h r : ℕ} (hr : r ≤ h)
    (he : U^2 = w^(2*h+1) • J)
    (hd : U*D+D*U+w^(h+1-r) • D^2 = -(w^(h+r) • J)) :
    (U+w^(h+1-r) • D)^2 = 0 := by
  rw [show 2*h+1 = (h+1-r)+(h+r) by omega] at he
  rw [corrected w U D J _ _ he,hd,add_neg_cancel,smul_zero]

theorem double (w : R) (U D J : Matrix ι ι R) {h : ℕ}
    (he : U^2 = w^(2*h+1) • J) (hw : w^(2*(h+1))=0)
    (hd : U*D+D*U = -(w^h • J)) :
    (U+w^(h+1) • D)^2 = 0 := by
  rw [show 2*h+1 = (h+1)+h by omega] at he
  rw [corrected w U D J _ _ he, hd, ← add_assoc,add_neg_cancel,
    zero_add,← mul_smul,← pow_add,show h+1+(h+1)=2*(h+1) by omega,hw,zero_smul]

theorem square_closes (w : R) (U J : Matrix ι ι R) {h : ℕ}
    (he : U^2 = w^(2*h+1) • J) (hw : w^(2*(h+1))=0) :
    U^4 = 0 := by
  rw [show 4=2*2 by decide, pow_mul,he,pow_two, Matrix.smul_mul,
      Matrix.mul_smul,← mul_smul,← pow_add,
      vanish w hw (r := 2*h+1+(2*h+1)) (by omega),zero_smul]

end KSRees