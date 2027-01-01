import PivotGateMultiply

namespace PivotGate

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}
variable {z : V} {C : Type*} [Ring C]

theorem commutator (h : Missing P A z) (s : Reduction C P A) (x y : C) :
    character h s (x*y-y*x) = 0 := by
  rw [map_sub,map_mul,map_mul,mul_comm,sub_self]

theorem annihilate (h : Missing P A z) (s : Reduction C P A) {x : C}
    (hx : Boundary P A (s.sp x)) : character h s x = 0 := by
  have ht := boundary_acts h.toMark hx z
  rw [reading h] at ht
  exact coefficient_zero h ht

theorem no_sum (h : Missing P A z) (s : Reduction C P A) {ι : Type*} [Fintype ι]
    (x y : ι → C) (c : C) (hc : Boundary P A (s.sp c)) :
    (1 : C) ≠ c+∑ i, (x i*y i-y i*x i) := by
  intro he
  have hh := congrArg (character h s) he
  simp only [map_one,map_add,annihilate h s hc,map_sum,commutator,Finset.sum_const_zero,
    add_zero] at hh
  exact one_ne_zero hh

end PivotGate
