import TiltInverseOver

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {S T : Module.End ℚ V} {A : Subalgebra ℚ (Module.End ℚ V)}
variable {ι : Type*} [Fintype ι]
variable {W D : ι → ℕ} {u : ι → ℕ → V} {r : ℕ}

def Inputs (u : ι → ℕ → V) (D : ι → ℕ) :=
  Submodule.span ℚ (Set.range (fun j => u j (D j)))

theorem low_inverse (he : E ∈ A) (hc : C ∈ A) (hu : ∀ j, Falls E C (W j) (u j))
    (h : ∀ j, D j + r < W j) :
    ∃ M ∈ A, ∀ x ∈ Inputs u D, M ((E^r) x) = x := by
  obtain ⟨S,hS,hs⟩ := poly_inverse (x:=fun j => u j (D j))
    (A.mul_mem (A.pow_mem hc r) (A.pow_mem he r))
    (fun i => eigen (hu i) (D i) r (h i))
  refine ⟨S*C^r,A.mul_mem hS (A.pow_mem hc r),?_⟩
  intro x hx
  have h' := hs x hx
  rw [mul_apply_eq_comp (C^r) (E^r)] at h'
  rw [mul_apply_eq_comp S (C^r)]
  exact h'

omit [Fintype ι] in
theorem also_high (X : Submodule ℚ V) (h : ∀ x ∈ X, S (T x) = x)
    (y : V) (hy : y ∈ X.map T) : T (S y) = y := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [h x hx]

end TiltInverse
