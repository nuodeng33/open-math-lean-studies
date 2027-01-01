import OddLiftTransfer

namespace OddLift

open Matrix Module TensorProduct

variable {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem root_on_line {A : Matrix ι ι F} {H : Matrix ι ι E} {a : L} {v : ι → L} {j : ι}
    (he : Odd (finrank F E)) (q : Fits ((algebraMap F E).mapMatrix A) H)
    (h : Line ((algebraMap F L).mapMatrix A) a v j) : Root (a^3+a) := by
  have ho : Odd (finrank L (L ⊗[F] E)) := odd_base (F := F) (E := E) (L := L) he
  exact descend_line (S := L ⊗[F] E) h ho (tensor_fits (L := L) q)

theorem no_odd_lift {A : Matrix ι ι F} {a : L} {v : ι → L} {j : ι}
    (he : Odd (finrank F E)) (h : Line ((algebraMap F L).mapMatrix A) a v j)
    (hn : ¬ Root (a^3+a)) : ¬ ∃ H : Matrix ι ι E, Fits ((algebraMap F E).mapMatrix A) H := by
  rintro ⟨H,hq⟩
  exact hn (root_on_line he hq h)

end OddLift
