import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.LinearCombination

namespace JetLength

open Module
variable {K Q V : Type} [Field K] [AddCommGroup Q] [Module K Q]
  [AddCommGroup V] [Module K V]

def vanishing (c : ℕ → Q →ₗ[K] V) : ℕ → Submodule K Q
  | 0 => ⊤
  | j+1 => vanishing c j ⊓ LinearMap.ker (c j)

def component (c : ℕ → Q →ₗ[K] V) (j : ℕ) :=
  LinearMap.range ((c j).domRestrict (vanishing c j))

def seen (c : ℕ → Q →ₗ[K] V) : ℕ → Submodule K V
  | 0 => ⊥
  | j+1 => seen c j ⊔ component c j

variable (c : ℕ → Q →ₗ[K] V)

theorem vanishing_iff (q : Q) (j : ℕ) :
    q ∈ vanishing c j ↔ ∀ i, i < j → c i q = 0 := by
  induction j with
  | zero => simp [vanishing]
  | succ j ih =>
    simp only [vanishing,Submodule.mem_inf,LinearMap.mem_ker,ih]
    exact ⟨fun h i hi => if he : i=j then he.symm ▸ h.2 else h.1 i (by omega),
      fun h => ⟨fun i hi => h i (by omega), h j (by omega)⟩⟩

theorem component_eq [FiniteDimensional K Q] (j : ℕ) :
    finrank K (component c j) + finrank K (vanishing c (j+1)) =
    finrank K (vanishing c j) := by
  let f := (c j).domRestrict (vanishing c j)
  have he : LinearMap.ker f =
      Submodule.comap (vanishing c j).subtype (vanishing c (j+1)) := by
    ext x
    simp [vanishing, f]
  have H := f.finrank_range_add_finrank_ker
  have hle : vanishing c (j+1) ≤ vanishing c j := by
    rw [vanishing]
    exact inf_le_left
  rw [he, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at H
  exact H

end JetLength
