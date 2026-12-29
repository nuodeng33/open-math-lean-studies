module

public import LogRank.PeriodFourier

/-! Iteration along the selected approximate periods. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {χ : I → G → ℝ} {H : AddSubgroup G} {S U : Finset G}

variable {F : G → Matrix J J ℝ} {v : G → J → ℝ}

def walk (U : Finset G) : ℕ → (G → Matrix J J ℝ) → G → Matrix J J ℝ
  | 0, f => f
  | k+1, f => smooth U (walk U k f)

omit [Fintype G] in
theorem walk_probe (hu : U.Nonempty) (hp : ∀ u ∈ U, Quasi S v F k u) (n : ℕ) (a : G) :
    read S v F a ≤ read S v (walk U n F) a + n * (2 * delta k) := by
  induction n generalizing a with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,smooth_read]
    have h (u : G) (he : u ∈ U) :
        read S v F a ≤ read S v (walk U n F) (a+u) + (↑(n+1:ℕ):ℝ)*(2*delta k) := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hp _ he a, ih (a+u)]
    have hs := avg_mono (U := U) h
    rw [avg_const hu,avg_add,avg_const hu] at hs
    exact hs

omit [Fintype G] [Fintype J] in
theorem walk_swap (U V : Finset G) (n : ℕ) (F : G → Matrix J J ℝ) :
    smooth V (walk U n F) = walk U n (smooth V F) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,walk,smooth_swap V,ih]

omit [Fintype J] in
theorem walk_coeff (hG : Spread.Binary G) (h : Signs χ) (U : Finset G) (i : I)
    (F : G → Matrix J J ℝ) (n : ℕ) (a b : J) :
    coef χ i (fun x => walk U n F x a b) =
      (avg U (χ i))^n * coef χ i (fun x => F x a b) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    simp only [walk,smooth_entry]
    rw [coef_smooth hG h i U (fun x => walk U n F x a b),ih,pow_succ',mul_assoc]

omit [Fintype J] in
theorem walk_error (hG : Spread.Binary G) (h : Signs χ)
    (hb : Balanced χ H U) (F : G → Matrix J J ℝ) (n : ℕ) (a b : J) (i : I) :
    let L := walk U n F
    (coef χ i (fun x => L x a b - smooth (points H) L x a b))^2 ≤
      ((1:ℝ)/2)^(2*n) * (coef χ i (fun x => F x a b))^2 := by
  dsimp only
  simp only [smooth_entry]
  rw [coef_sub χ i (fun x => walk U n F x a b),
    coef_smooth hG h i (points H) (fun x => walk U n F x a b),walk_coeff hG h]
  by_cases hi : trivialOn χ H i
  · have hh : avg (points H) (χ i) = 1 :=
      (avg_congr (fun x hx => hi x (mem_points.mp hx))).trans (avg_const (has_zero H) 1)
    rw [hh,one_mul,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [freq_avg hG h hi,zero_mul,sub_zero,mul_pow,Nat.mul_comm 2 n,pow_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs,abs_pow]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hb i hi) _) _

end LogRank.Periods
