import PivotGateResidue

namespace PivotGate

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}
variable {z : V} {C : Type*} [Ring C]

theorem oblique (h : Missing P A z) (s : Reduction C P A)
    {ι : Type*} [Fintype ι] (x y : ι → C)
    (c k : C) (hc : Boundary P A (s.sp c)) {n : ℕ} (hk : k^n=0) :
    (1 : C) ≠ (c+k)+∑ i, (x i*y i-y i*x i) := by
  obtain ⟨φ,_,hp⟩ := residue h s
  have hc' := hp c hc
  have hk' : φ k = 0 := by
    by_contra hn
    have hh := pow_ne_zero n hn
    rw [← map_pow,hk,map_zero] at hh
    exact hh rfl
  have hzero (i : ι) : φ (x i*y i-y i*x i) = 0 := by
    rw [map_sub,map_mul,map_mul,mul_comm,sub_self]
  intro he
  have hh := congrArg φ he
  simp only [map_one,map_add,hc',hk',map_sum,hzero,Finset.sum_const_zero,add_zero] at hh
  exact one_ne_zero hh

end PivotGate
