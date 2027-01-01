import OddLiftScalar

namespace OddLift

open Matrix Module TensorProduct

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem power_eigen {A : Matrix ι ι R} {a : R} {v : ι → R}
    (h : A *ᵥ v = a • v) (n : ℕ) : (A^n) *ᵥ v = a^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mulVec_mulVec,h,mulVec_smul,ih,smul_smul,pow_succ']

theorem cubic_eigen {A : Matrix ι ι R} {a : R} {v : ι → R}
    (h : A *ᵥ v = a • v) : (A^3+A) *ᵥ v = (a^3+a) • v := by
  rw [add_mulVec, power_eigen h,h, add_smul]

end OddLift
