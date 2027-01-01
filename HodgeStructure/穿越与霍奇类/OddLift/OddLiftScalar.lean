import OddLiftKernel

namespace OddLift

open Matrix Module TensorProduct

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem preserve {A H : Matrix ι ι R} {a : R} {v : ι → R} {j : ι}
    (q : Fits A H) (h : Line A a v j) :
    H *ᵥ v = (H *ᵥ v) j • v := by
  apply h.2.2
  rw [mulVec_mulVec,q.1,← mulVec_mulVec,h.2.1,mulVec_smul]

omit [DecidableEq ι] in
theorem unique_scalar {A : Matrix ι ι R} {a b c : R} {v : ι → R} {j : ι}
    (h : Line A a v j) (he : b • v = c • v) : b = c := by
  have hh := congrFun he j
  simpa only [Pi.smul_apply,smul_eq_mul,normalized h,mul_one] using hh

end OddLift
