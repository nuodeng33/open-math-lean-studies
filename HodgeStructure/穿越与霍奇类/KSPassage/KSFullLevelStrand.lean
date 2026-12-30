import KSFullLevelDegree

namespace KSLevel
open Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {I J : Type} {A : ℤ → Submodule ℂ M} {B : ℤ → Submodule ℂ N}
  {C : ℤ → Submodule ℂ P} {d e : ℤ}

variable {f : M →+ N}

/-- The cochain spaces carry ordinary complex-linear maps at each integer degree. -/
def Hom.strand (h : Hom A B d f) (i : ℤ) : A i →ₗ[ℂ] B (i+d) where
  toFun x := ⟨f x.val,h.degree i x.val x.property⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (h.scales _ _)

theorem Hom.integer (h : Hom A B d f) (z : ℤ) : Hom A B d (z • f) := by
  constructor
  · intro r x
    rw [AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,h.scales,smul_comm]
  intro i x a
  rw [AddMonoidHom.smul_apply]
  exact zsmul_mem (h.degree _ _ a) z

theorem combine (s : Finset I) (F : I → M →+ N) (h : ∀ i ∈ s, Hom A B d (F i)) :
    Hom A B d (∑ i ∈ s, F i) := by
  constructor
  · intro r x
    rw [AddMonoidHom.finsetSum_apply,AddMonoidHom.finsetSum_apply,smul_sum]
    exact sum_congr rfl (fun i u => (h i u).scales _ _)
  intro j x e
  rw [AddMonoidHom.finsetSum_apply]
  exact Submodule.sum_mem _ (fun i u => (h i u).degree _ _ e)

structure Complex (A : Weight M) (D : M →+ M) : Prop where
  moves : Hom A A 1 D
  closed : ∀ x, D (D x) = 0

theorem Complex.square {D : M →+ M} (h : Complex A D) (i : ℤ) :
    (h.moves.strand (i+1)).comp (h.moves.strand i) = 0 := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (h.closed _)

end
end KSLevel