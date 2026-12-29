module

public import LogRank.WeavePair
public import LogRank.WeaveSeries

/-! One normalization for both stars. The diagonal is controlled by a geometric series. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype I] {u v w z : I → ℝ}

theorem self_bound (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (ht : (u ⬝ᵥ v)^2 = t^2) (h : (m:ℝ)*n*t^2 ≤ ρ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1/4) :
    pairing u v u v m n m ≤ 1+4*ρ/3 := by
  have he (j : ℕ) (hj : j ∈ range (min m n + 1)) :
      piece u v u v m n m j = (t^2)^j := by
    have hj' := (le_min_iff.mp (Nat.le_of_lt_succ (mem_range.mp hj))).1
    rw [piece,hu,hv,show m-(m-j)=j by omega,one_pow,one_pow,one_mul,mul_one,
      dotProduct_comm v,← mul_pow,← sq,ht]
  exact le_trans (le_of_eq (sum_congr rfl fun j hj => by rw [he j hj])) (self_sum h h₀ h₁)

theorem packet_bound [Fintype Z] [DecidableEq Z] (hd : Fintype.card Z = m+n)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (ht : (u ⬝ᵥ v)^2 = t^2)
    (h : (m:ℝ)*n*t^2 ≤ ρ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1/4) :
    packet Z u v m ⬝ᵥ packet Z u v m ≤
      ((m+n).choose m:ℝ)*(1+4*ρ/3) := by
  rw [packet_dot _ _ _ _ hd]
  exact mul_le_mul_of_nonneg_left (self_bound hu hv ht h h₀ h₁) (by positivity)

/-- Both sides use the same normalization. -/
def count (m n : ℕ) : ℝ := ((m+1+n).choose (m+1):ℝ) * (m+1:ℝ)

theorem count_pos (m n : ℕ) : 0 < count m n := by
  have h := Nat.choose_pos (show m+1 ≤ m+1+n from by omega)
  unfold count
  positivity

theorem other_count (m n : ℕ) :
    count m n = ((m+(n+1)).choose m:ℝ)*(n+1:ℝ) := by
  unfold count
  rw [show m+1+n=m+n+1 by omega,show m+(n+1)=m+n+1 by omega]
  have ha := Nat.add_one_mul_choose_eq (m+n) m
  have hb := Nat.choose_mul_succ_eq (m+n) m
  rw [show m+n+1-m=n+1 by omega,mul_comm] at hb
  exact_mod_cast ha.symm.trans hb

end LogRank.Weave
