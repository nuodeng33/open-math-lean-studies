import TiltInverseMany

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {S T : Module.End ℚ V} {A : Subalgebra ℚ (Module.End ℚ V)}
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem on_span {x : ι → V} (h : ∀ i, S (T (x i)) = x i) (y : V)
    (hy : y ∈ Submodule.span ℚ (Set.range x)) : S (T y) = y := by
  let Z := LinearMap.ker (S*T-1)
  have le : Submodule.span ℚ (Set.range x) ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (S*T-1) (x i) = 0
    rw [LinearMap.sub_apply,mul_apply_eq_comp,h,one_apply_eq_self,sub_self]
  have e : (S*T-1) y = 0 := le hy
  rwa [LinearMap.sub_apply,mul_apply_eq_comp,one_apply_eq_self,sub_eq_zero] at e

theorem poly_inverse {x : ι → V} (ht : T ∈ A)
    (h : ∀ i, ∃ a : ℚ, a ≠ 0 ∧ T (x i) = a • x i) :
    ∃ S ∈ A, ∀ y ∈ Submodule.span ℚ (Set.range x), S (T y) = y := by
  obtain ⟨S,hS,hs⟩ := interpolate x ht h Finset.univ
  exact ⟨S,hS,on_span (fun i => hs i (Finset.mem_univ i))⟩

end TiltInverse
