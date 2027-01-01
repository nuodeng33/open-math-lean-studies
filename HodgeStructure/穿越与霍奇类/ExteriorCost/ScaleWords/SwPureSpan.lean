import SwSlope

namespace ScaleWords

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {P Q F : Submodule K A} {x y z : A} {n : ℕ}

def powers (P : Submodule K A) (n : ℕ) : Submodule K A :=
    Submodule.span K {z : A | ∃ x ∈ P, ∃ i ≤ n, z = x^i}

theorem in_power (p : x ∈ P) (i : ℕ) (u : i ≤ n) : x^i ∈ powers P n :=
  Submodule.subset_span ⟨_,p,_,u,rfl⟩

theorem powers_mono (P : Submodule K A) {n m : ℕ} (u : n ≤ m) :
    powers P n ≤ powers P m := by
  apply Submodule.span_le.mpr
  rintro z ⟨x,h,i,l,rfl⟩
  exact in_power h _ (le_trans l u)

theorem slope_in [CharZero K] (u : x ∈ P) (v : y ∈ P) (n : ℕ) :
    slope x y n (0:K) ∈ powers P n := by
  apply poly_all _ (slope_poly x y n) 0
  intro m hm
  have h := (powers P n).sub_mem (in_power (P.add_mem v (P.smul_mem (m:K) u)) n le_rfl)
    (in_power v _ le_rfl)
  rw [← slope_diff] at h
  have z := (powers P n).smul_mem (m:K)⁻¹ h
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))] at z

end ScaleWords
