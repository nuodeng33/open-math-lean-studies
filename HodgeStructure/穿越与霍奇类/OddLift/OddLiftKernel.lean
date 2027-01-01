import OddLiftDual

namespace OddLift

open Matrix Module TensorProduct

variable {L S ι : Type*} [Field L] [CommRing S] [Algebra L S] [Fintype ι] [DecidableEq ι]

theorem lift_line {A : Matrix ι ι L} {a : L} {v : ι → L} {j : ι} (h : Line A a v j) :
    Line ((algebraMap L S).mapMatrix A) (algebraMap L S a) (algebraMap L S ∘ v) j := by
  refine ⟨?_,lift_vec _ h.2.1,?_⟩
  · simp [normalized h]
  intro w hw
  funext i
  apply test (L := L)
  intro f
  have hfi := congrFun (h.2.2 (f ∘ w) (test_vector f hw)) i
  change f (w i) = f (w j * algebraMap L S (v i))
  rw [mul_comm,test_entry,mul_comm]
  exact hfi

end OddLift
