import SwPBW

namespace ScaleWords

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {P Q F : Submodule K A} {x y z : A} {n : ℕ}

inductive Via (P : Submodule K A) : A → Prop
  | start : Via P 1
  | append {x z : A} (r : Via P z) (p : x ∈ P) : Via P (z*x)
  | zero : Via P 0
  | add {x y : A} (p : Via P x) (q : Via P y) : Via P (x+y)
  | scale {x : A} (c : K) (p : Via P x) : Via P (c • x)

theorem pbw [CharZero K] (d : Lie P) (h : Via P x) :
    ∃ n, x ∈ powers P n := by
  induction h with
  | start =>
    have z := in_power P.zero_mem 0 le_rfl
    rw [pow_zero] at z
    exact ⟨0,z⟩
  | append _ p ih =>
    obtain ⟨n,r⟩ := ih
    exact ⟨n+1,advance d n _ r _ p⟩
  | zero => exact ⟨0,(powers P 0).zero_mem⟩
  | add _ _ l r =>
    obtain ⟨i,u⟩ := l
    obtain ⟨j,v⟩ := r
    exact ⟨i+j,(powers P (i+j)).add_mem (powers_mono P (by omega) u)
      (powers_mono P (by omega) v)⟩
  | scale c _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,(powers P n).smul_mem c h⟩

end ScaleWords
