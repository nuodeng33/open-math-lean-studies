module

public import LogRank.VariancePayment

/-! Pack many binary rows while pinning a prescribed output bit.
The ball estimate counts an exponential moment exactly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

def distN (x y : Bits n) := ∑ i, if x i = y i then (0:ℕ) else 1

def weight (x y : Bits n) := ∏ i, if x i = y i then (2:ℕ) else 1

theorem dist_comm (x y : Bits n) : distN x y = distN y x := by
  simp only [distN,eq_comm]

theorem weight_row (x : Bits n) : ∑ y, weight x y = 3^n := by
  let w (i : Fin n) (b : Bool) : ℕ := if x i = b then 2 else 1
  have he (i) : ∑ b : Bool, w i b = 3 := by
    cases hv : x i <;> simp [w,hv]
  rw [show (∑ y, weight x y) = ∏ i, ∑ b : Bool, w i b from (Fintype.prod_sum w).symm]
  simp only [he,prod_const,card_univ,Fintype.card_fin]

theorem weight_id (x y : Bits n) : 2^distN x y*weight x y = 2^n := by
  rw [distN,weight,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  have hh (i : Fin n) :
      (2:ℕ)^(if x i = y i then (0:ℕ) else 1)*(if x i = y i then 2 else 1) = 2 := by
    split <;> norm_num
  simp only [hh,prod_const,card_univ,Fintype.card_fin]

theorem ball_size (x : Bits (8*m)) :
    (univ.filter (fun y => distN x y < m)).card ≤ 2^(6*m) := by
  let S := univ.filter (fun y => distN x y < m)
  have hh (y) (hy : y ∈ S) : 2^(7*m) ≤ weight x y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (distN x y))
    rw [weight_id,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := (mem_filter.mp hy).2
    omega
  have hu := (sum_le_sum hh).trans (sum_le_sum_of_subset (subset_univ S))
  rw [weight_row,sum_const,smul_eq_mul] at hu
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (7*m))
  apply hu.trans
  rw [← pow_add,show 6*m+7*m=13*m by omega,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem pack (hm : 3 ≤ m) :
    ∃ S : Finset (Bits (8*m)), 2^m < S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → m ≤ distN x y := by
  let R := fun x y : Bits (8*m) => distN x y < m
  have hh (x) (_ : x ∈ (univ : Finset (Bits (8*m)))) :
      (around univ R x).card < 2^(6*m)+1 := by
    have he : around univ R x = univ.filter (fun y => distN x y < m) := by
      ext i
      simp [around,R]
    rw [he]
    exact Nat.lt_succ_of_le (ball_size x)
  have hv : 2^m*(2*(2^(6*m)+1)) < (univ : Finset (Bits (8*m))).card := by
    simp only [card_univ,Bits,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [show 8*m = m+7*m by omega,pow_add]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos m)
    have he := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 6*m+3 ≤ 7*m by omega)
    rw [pow_add] at he
    have := Nat.two_pow_pos (6*m)
    omega
  obtain ⟨S,_,hs,he⟩ := select_both R _ _ hh hv
  exact ⟨S,hs,fun x hx y hy hn => le_of_not_gt (he x hx y hy hn)⟩

end LogRank.Corners
