import EllipticGateDirect

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]
  (s : System K H I)

theorem select (J : Finset I) (h : I → H) (hr : ∀ j ∈ J, h j ∈ reading s j)
    {i : I} (hi : i ∈ J) :
    s.L i (∑ j ∈ J, h j) = s.L i (h i) := by
  rw [map_sum]
  exact Finset.sum_eq_single_of_mem i hi (fun j hj hij => foreign s hij (hr j hj))

variable [CharZero K]

theorem no_exchange (J : Finset I) (h : I → H) (hr : ∀ j ∈ J, h j ∈ reading s j)
    {b : I} (hs : ∑ j ∈ J, h j ∈ full s b) :
    ∀ i ∈ J, h i ∈ full s i := by
  intro i hi
  exact pure s i (hr i hi) ((select s J h hr hi).symm.trans (total_zero s hs i))

theorem coefficient (J : Finset I) (h : I → H) (hr : ∀ j ∈ J, h j ∈ reading s j)
    {i : I} (hi : i ∈ J) (H0 : ∀ i, s.L i (∑ j ∈ J, h j) = 0) :
    h i ∈ full s i :=
  pure s i (hr i hi) ((select s J h hr hi).symm.trans (H0 i))

end EllipticGate
