module

public import LogRank.RankRamseyPower

/-! For two colors symmetrize by agreement of the two directed
answers. This automatically gives a true diagonal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

def agree (x : Layer N) : Layer N :=
  fun i j => decide (x i j = x j i)

theorem agree_symm (x : Layer N) : Function.swap (agree x) = agree x := by
  funext i j
  simp only [Function.swap,agree,eq_comm (a := x j i)]

theorem agree_diag (x : Layer N) (i : Fin N) : agree x i i = true := by simp [agree]

theorem agree_rank (x : Layer N) :
    (bitMatrix (agree x)).rank ≤ 2*((bitMatrix x).rank+1)^2 := by
  let y := Function.swap x
  let u := fun i j => !(x i j)
  let v := Function.swap u
  have he : bitMatrix (agree x) = both x y - (0 - both u v) := by
    ext i j
    cases ha : x i j <;> cases hb : x j i <;>
      norm_num [agree,both,y,u,v,Function.swap,ha,hb]
  have hm : (bitMatrix u).rank ≤ (bitMatrix x).rank+1 := by
    have h : bitMatrix u = colorMatrix x false := by ext; simp [u]
    rw [h]
    exact color_rank_le _ _
  have hx : (both x y).rank ≤ ((bitMatrix x).rank+1)^2 := by
    apply (meet_rank x y).trans
    rw [show y = Function.swap x from rfl,swap_rank x,sq]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hy : (both u v).rank ≤ ((bitMatrix x).rank+1)^2 := by
    apply (meet_rank u v).trans
    rw [show v = Function.swap u from rfl,swap_rank u,sq]
    exact Nat.mul_le_mul hm hm
  rw [he,two_mul]
  apply (rank_sub _ _).trans
  apply Nat.add_le_add hx
  apply (rank_sub _ _).trans
  simpa using hy

def graph (z : Sample N n q) := agree (directed z)

theorem graph_rank (z : Sample N n q) (hq : 0 < q) :
    (bitMatrix (graph z)).rank ≤ 2*((7*q)^(2^n)+1)^2 :=
  (agree_rank _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (directed_rank z hq) _) 2))

def mono (g : Layer N) (m : ℕ) : Prop :=
  ∃ (b : Bool) (a : Fin m ↪ Fin N), ∀ i j, i ≠ j → g (a i) (a j) = b

end LogRank.FourTree
