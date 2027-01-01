import PivotGateVisible

namespace PivotGate

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}
variable {z : V}

noncomputable def value (h : Missing P A z) (f : Module.End K V) : K :=
  Classical.choose (h.line (f z))

theorem reading (h : Missing P A z) (f : Module.End K V) :
    P (f z) = value h f • z :=
  Classical.choose_spec (h.line (f z))

theorem independent (h : Missing P A z) {f g : Module.End K V}
    (hc : Boundary P A (f-g)) : value h f = value h g := by
  have hx := boundary_sub h.toMark hc z
  rw [reading h,reading h] at hx
  exact coefficient_eq h hx

theorem identified (h : Missing P A z) {f : Module.End K V} {c : K}
    (hc : P (f z) = c • z) : value h f = c := by
  apply coefficient_eq h
  rw [← reading h,hc,sub_self]
  exact A.zero_mem

end PivotGate
