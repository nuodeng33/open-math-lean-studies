import OddLiftValue

namespace OddLift

open Matrix Module TensorProduct

variable {L S ι : Type*} [Field L] [CommRing S] [Algebra L S] [Fintype ι] [DecidableEq ι]

theorem descend_line {A : Matrix ι ι L} {a : L} {v : ι → L} {j : ι}
    (h : Line A a v j) (hn : Odd (finrank L S)) {H : Matrix ι ι S}
    (q : Fits ((algebraMap L S).mapMatrix A) H) : Root (a^3+a) := by
  apply odd_norm hn
  rw [map_add,map_pow]
  exact scalar_root q (lift_line h)

end OddLift
