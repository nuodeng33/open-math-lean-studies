import IncidenceSumSharp

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

def Tests (put : ∀ i, A i →+ M) (get : ∀ i, M →+ A i) : Prop :=
  (∀ i x, get i (put i x) = x) ∧
  (∀ i j, i < j → ∀ x, get i (put j x) = 0)

noncomputable def assemble (put : ∀ i, A i →+ M) : (∀ i, A i) →+ M where
  toFun v := ∑ i, put i (v i)
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

def read (get : ∀ i, M →+ A i) : M →+ (∀ i, A i) where
  toFun x i := get i x
  map_zero' := by ext i; exact map_zero (get i)
  map_add' x y := by ext i; exact map_add (get i) x y

theorem coordinate (put : ∀ i, A i →+ M) (get : ∀ i, M →+ A i)
    (v : ∀ i, A i) (j : Fin n) :
    read get (assemble put v) j = ∑ i, get j (put i (v i)) := by
  exact map_sum (get j) (fun i => put i (v i)) univ

end IncidenceSum
