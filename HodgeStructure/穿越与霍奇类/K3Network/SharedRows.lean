import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace KSShared
open Module

abbrev Space (K : Type) (q : ℕ) := Fin q → K

/-- Matrix data along the one moving fibre of note 100.
The fixed index marks the chosen inverse image. -/
structure Rows (K X : Type) [Field K] (m n d : ℕ) where
  point : X
  root : Fin n
  left : X → Fin n → Space K d →ₗ[K] Space K m
  right : X → Fin n → Space K m →ₗ[K] Space K d
  traceEq : ∀ x v, ∑ i, left x i (right x i v) = v
  frame : ∀ x, left x root = left point root
  detect : ∀ (z : Space K d →ₗ[K] K), z ≠ 0 →
    ∀ v : Space K m, v ≠ 0 → ∃ x, z (right x root v) ≠ 0

namespace Rows
variable {K X : Type} [Field K] {m n d : ℕ}
variable (T : Rows K X m n d)

def stack (x : X) : Space K m →ₗ[K] (Fin n → Space K d) := LinearMap.pi (T.right x)

include T

theorem faithful (x : X) : Function.Injective (T.stack x) := by
  intro a b h
  have eq : (∑ i, T.left x i (T.right x i a)) = ∑ i, T.left x i (T.right x i b) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (T.left x i) (congrFun h i)
  simpa only [T.traceEq] using eq

theorem cost : m ≤ n*d := by
  have h := LinearMap.finrank_le_finrank_of_injective (T.faithful T.point)
  simpa [Space,Module.finrank_pi_fintype] using h

theorem square (h : n*d=m) (x : X) (w : Space K d) :
    T.right x T.root (T.left T.point T.root w) = w := by
  have hd : finrank K (Space K m) = finrank K (Fin n → Space K d) := by
    conv => rhs; rw [Module.finrank_pi_fintype]
    simp [Space,h]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (T.faithful x)
  obtain ⟨u,hu⟩ := sur (fun i => if i=T.root then w else 0)
  have hp : ∀ i, T.right x i u = if i=T.root then w else 0 := fun i => congrFun hu i
  have e := T.traceEq x u
  rw [Finset.sum_eq_single_of_mem T.root (Finset.mem_univ _) (by
    intro i _ hi
    rw [hp,ite_eq_right hi,map_zero]), hp, ite_eq_left rfl, T.frame] at e
  rw [e,hp,ite_eq_left rfl]

theorem strict (hd : 2 ≤ d) : m < n*d := by
  apply lt_of_le_of_ne T.cost
  intro h
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; contradiction
  let w : Space K d := fun k => if k=i then 1 else 0
  let v := T.left T.point T.root w
  let z : Space K d →ₗ[K] K := LinearMap.proj j
  have hz : z ≠ 0 := by
    intro hz
    have hh := LinearMap.congr_fun hz (fun _ => 1)
    simp [z] at hh
  have hv : v ≠ 0 := by
    intro hv
    have e := T.square h.symm T.point w
    change T.right T.point T.root v = w at e
    rw [hv,map_zero] at e
    have eq := congrFun e i
    simp [w] at eq
  obtain ⟨x,hx⟩ := T.detect z hz v hv
  apply hx
  change T.right x T.root (T.left T.point T.root w) j = 0
  rw [T.square h.symm]
  exact ite_eq_right hji

theorem several (hm : 2 ≤ m) : 2 ≤ n := by
  by_contra hn
  have hn1 : n = 1 := by have := T.root.isLt; omega
  have one (x : X) (v : Space K m) : T.left T.point T.root (T.right x T.root v) = v := by
    have h := T.traceEq x v
    rw [Finset.sum_eq_single_of_mem T.root (Finset.mem_univ _) (by
      intro j _ hj
      exact (hj (Fin.ext (by omega))).elim),T.frame] at h
    exact h
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  let z : Space K d →ₗ[K] K := (LinearMap.proj i).comp (T.left T.point T.root)
  let v : Space K m := fun k => if k=j then 1 else 0
  have hz : z ≠ 0 := by
    intro hz
    have hh := LinearMap.congr_fun hz (T.right T.point T.root (fun _ => 1))
    simp [z,one] at hh
  have hv : v ≠ 0 := by
    intro hv
    have hv' := congrFun hv j
    simp [v] at hv'
  obtain ⟨x,hx⟩ := T.detect z hz v hv
  apply hx
  change T.left T.point T.root (T.right x T.root v) i = 0
  rw [one]
  exact ite_eq_right hij

end Rows
end KSShared
