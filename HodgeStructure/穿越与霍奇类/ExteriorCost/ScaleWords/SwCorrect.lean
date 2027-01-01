import SwIdentities

namespace ScaleWords

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {P Q F : Submodule K A} {x y z : A} {n : ℕ}

def Lie (P : Submodule K A) := ∀ x ∈ P, ∀ y ∈ P, x*y-y*x ∈ P

def Advances (P : Submodule K A) (n : ℕ) :=
  ∀ z ∈ powers P n, ∀ x ∈ P, z*x ∈ powers P (n+1)

def Correct (P : Submodule K A) (n : ℕ) :=
  ∀ x ∈ P, ∀ y ∈ P,
    (↑(n+1:ℕ):K) • (y^n*x)-slope x y (n+1) (0:K) ∈ powers P n

theorem start_correct (P : Submodule K A) : Correct P 0 := by
  intro x _ y _
  rw [poly_zero,slope,zero_mul,zero_add,Nat.cast_one,one_smul,zero_add,sub_self]
  exact (powers P 0).zero_mem

theorem grow (d : Lie P) (h : Correct P n) (u : Advances P n) : Correct P (n+1) := by
  intro x p y q
  rw [correction]
  exact (powers P (n+1)).add_mem (u _ (h x p y q) y q)
    ((powers P (n+1)).smul_mem _ (u _ (in_power q n le_rfl) _ (d y q x p)))

theorem pivot [CharZero K] (h : Correct P n) (u : y ∈ P) (v : x ∈ P) :
    y^n*x ∈ powers P (n+1) := by
  have p := powers_mono P (Nat.le_succ n) (h x v y u)
  have z := (powers P (n+1)).add_mem p (slope_in v u (n+1))
  rw [sub_add_cancel] at z
  have d := (powers P (n+1)).smul_mem ((↑(n+1:ℕ):K))⁻¹ z
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))] at d

end ScaleWords
