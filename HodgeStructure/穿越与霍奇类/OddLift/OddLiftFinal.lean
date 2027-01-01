import OddLiftNormPair

namespace OddLift

open Matrix Module TensorProduct

variable {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem line_iff {A : Matrix ι ι L} {a : L} :
    SimpleLine A a ↔ ∃ (v : ι → L) (j : ι), Line A a v j := by
  constructor
  · rintro ⟨v,hv,he,hg⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    change v j ≠ 0 at hj
    refine ⟨_,j,unit_vector hj,?_,?_⟩
    · rw [mulVec_smul,he,smul_comm]
    intro w hw
    obtain ⟨z,rfl⟩ := hg w hw
    exact scale hj z
  rintro ⟨v,j,h⟩
  refine ⟨v,?_,h.2.1,fun w hw => ⟨w j,h.2.2 w hw⟩⟩
  intro hz
  have h1 := normalized h
  rw [hz,Pi.zero_apply] at h1
  exact zero_ne_one h1

theorem root_after_odd {A : Matrix ι ι F} {a : L} {H : Matrix ι ι E}
    (he : Odd (finrank F E)) (q : Fits ((algebraMap F E).mapMatrix A) H)
    (h : SimpleLine ((algebraMap F L).mapMatrix A) a) :
    ∃ b : L, b^2 = a^3+a := by
  obtain ⟨_,_,hv⟩ := line_iff.mp h
  exact root_on_line he q hv

theorem obstruction {A : Matrix ι ι F} {a : L}
    (h : SimpleLine ((algebraMap F L).mapMatrix A) a) (hr : ¬Root (a^3+a))
    {H : Matrix ι ι E} (q : Fits ((algebraMap F E).mapMatrix A) H) :
    ¬Odd (finrank F E) :=
  fun he => hr (root_after_odd he q h)

end OddLift
