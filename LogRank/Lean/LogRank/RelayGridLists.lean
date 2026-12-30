module

public import LogRank.RelayGridWord

/-! One-sided lists may be chosen separately at every retained word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RelayGrid

open Finset Grid Signal FourTree LogRank.Positive

variable {X Y I J : Type} {s n T b K : ℕ}

private theorem one_guess [Fintype J] (z : J → Fin s → Bool) (w : Fin s → Bool) :
    avg (fun j => if z j = w then (1:ℝ) else 0) ≤
      avg (fun d => |avg (fun j => charWord d (z j))|) := by
  simp only [word_eq]
  rw [avg_comm]
  apply avg_le
  intro d
  rw [avg_mul_right]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_charWord,mul_one]

theorem one_list [Fintype J] (z : J → Fin s → Bool)
    (A : Finset (Fin s → Bool)) (hA : A.card ≤ K) :
    avg (fun j => if z j ∈ A then (1:ℝ) else 0) ≤
      (K:ℝ) * avg (fun d => |avg (fun j => charWord d (z j))|) := by
  have h (t : Fin s → Bool) : (if t ∈ A then (1:ℝ) else 0) =
      ∑ w ∈ A, if t = w then (1:ℝ) else 0 := by simp
  have he : avg (fun j => if z j ∈ A then (1:ℝ) else 0) =
      ∑ w ∈ A, avg (fun j => if z j = w then (1:ℝ) else 0) := by
    simp only [h,avg,← sum_div]
    rw [sum_comm]
  rw [he]
  apply (sum_le_card_nsmul _ _ _ (fun w _ => one_guess z w)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA)
    (mean_nonneg fun _ => abs_nonneg _)

private theorem density_power (hb : b ≤ n*T) :
    ((2^b:ℕ):ℝ)^T * ((2^b:ℕ):ℝ)^T ≤ ((2:ℝ)^(2*n))^(T*T) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  exact (Nat.add_le_add (Nat.mul_le_mul_right T hb) (Nat.mul_le_mul_right T hb)).trans_eq
    (by ring)

variable [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [Nonempty I] [Nonempty J] [Nonempty X] [Nonempty Y]

theorem character_bound {f : X → Y → Bool} (hT : 4 ≤ T) (he : Even T)
    (hM : (2:ℝ)^(T*T) * ParityGrid.moment f T ≤ 2^T) (hb : b ≤ n*T)
    (e : I → Fin s → X) (d : J → Fin s → Y)
    (hi : Function.Injective e) (hj : Function.Injective d)
    (hI : Fintype.card (Fin s → X) ≤ 2^b * Fintype.card I)
    (hJ : Fintype.card (Fin s → Y) ≤ 2^b * Fintype.card J)
    (a : Fin s → Bool) :
    avg (fun i => |avg (fun j => charWord a (addr f (e i) (d j)))|) ≤
      2^(2*n) * ∏ k, factor (a k) := by
  have hF : 0 ≤ ∏ k, factor (a k) := prod_nonneg fun _ _ => factor_nonneg _
  have ht : 0 < T := by omega
  apply le_of_pow_le_pow_left₀ (by positivity : T*T ≠ 0) (by positivity)
  apply (restricted_panel e d hi hj hI hJ (fun x y => charWord a (addr f x y)) he).trans
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul (density_power hb) (word_panel hT he hM a)
    (mean_nonneg fun _ => he.pow_nonneg _) (by positivity)

theorem list_bound {f : X → Y → Bool} (hT : 4 ≤ T) (he : Even T)
    (hM : (2:ℝ)^(T*T) * ParityGrid.moment f T ≤ 2^T) (hb : b ≤ n*T)
    (e : I → Fin s → X) (d : J → Fin s → Y)
    (hi : Function.Injective e) (hj : Function.Injective d)
    (hI : Fintype.card (Fin s → X) ≤ 2^b * Fintype.card I)
    (hJ : Fintype.card (Fin s → Y) ≤ 2^b * Fintype.card J)
    (A : I → Finset (Fin s → Bool)) (hA : ∀ i, (A i).card ≤ K) :
    avg (fun i => avg (fun j => if addr f (e i) (d j) ∈ A i then (1:ℝ) else 0)) ≤
      (K:ℝ) * (2^(2*n) * (7/8:ℝ)^s) := by
  apply (avg_le (fun i => one_list (fun j => addr f (e i) (d j)) (A i) (hA i))).trans
  rw [avg_mul_left,avg_comm,← factor_avg,← avg_mul_left ((2:ℝ)^(2*n))]
  exact mul_le_mul_of_nonneg_left
    (avg_le (character_bound hT he hM hb e d hi hj hI hJ)) (by positivity)

end LogRank.RelayGrid
