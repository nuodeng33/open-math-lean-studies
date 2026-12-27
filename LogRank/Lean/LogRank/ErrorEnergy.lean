module

public import LogRank.RootRankBound

/-!
A fixed error color. On an arbitrary error-rate scale d the
energy of the incidence matrix is controlled by its density.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SparsePhase

open Matrix Finset LogRank.Positive

variable {X Y : Type} [Fintype X] [Fintype Y]

def error (f : X → Y → Bool) (b : Bool) := colorMatrix f (!b)

omit [Fintype X] [Fintype Y] in
theorem entry (f : X → Y → Bool) (b : Bool) (x y) :
    error f b x y = if f x y = b then 0 else (1:ℝ) := by
  cases b <;> cases h : f x y <;> simp [error,h]

omit [Fintype X] [Fintype Y] in
theorem count (f : X → Y → Bool) (b : Bool) (S : Finset X) (T : Finset Y) :
    ∑ x ∈ S, ∑ y ∈ T, error f b x y = (misses f S T b:ℝ) := by
  simp only [entry,miss_total]

theorem column_energy (f : X → Y → Bool) (b : Bool) :
    ∑ y, ∑ x, error f b x y ^ 2 = (misses f univ univ b:ℝ) := by
  rw [sum_comm,← count]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [entry]
  split <;> norm_num

def SparseAt (f : X → Y → Bool) (b : Bool) (d : ℕ) :=
  2*d*misses f univ univ b ≤ Fintype.card X*Fintype.card Y

theorem minority (f : X → Y → Bool) : ∃ b, SparseAt f b 1 := by
  have hh : (misses f univ univ false:ℝ) + misses f univ univ true =
      Fintype.card X*(Fintype.card Y:ℝ) := by
    rw [← count,← count,← sum_add_distrib]
    have he (x y) : error f false x y + error f true x y = 1 := by
      cases h : f x y <;> simp [entry,h]
    simp only [← sum_add_distrib,he,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have he' : misses f univ univ false + misses f univ univ true =
      Fintype.card X*Fintype.card Y := by exact_mod_cast hh
  by_cases h : SparseAt f false 1
  · exact ⟨false,h⟩
  exact ⟨true,by unfold SparseAt at *; omega⟩

end LogRank.SparsePhase
