import OddLiftEigen

namespace OddLift

open Matrix Module TensorProduct

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem scalar_value {A H : Matrix ι ι R} {a : R} {v : ι → R} {j : ι}
    (q : Fits A H) (h : Line A a v j) :
    ((H *ᵥ v) j)^2 = a^3+a := by
  apply unique_scalar h
  rw [← power_eigen (preserve q h),q.2,cubic_eigen h.2.1]

theorem scalar_root {A H : Matrix ι ι R} {a : R} {v : ι → R} {j : ι}
    (q : Fits A H) (h : Line A a v j) : Root (a^3+a) := ⟨_,scalar_value q h⟩

end OddLift
