module

public import LogRank.BitTransfer

/-! Two independent sign words. Their inner product has mean
zero and second moment equal to the length, even fixing one
word arbitrarily. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive

def hits (x y : Bits d) := ∑ i, sign (x i) * sign (y i)

theorem hits_comm (x y : Bits d) : hits x y = hits y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem hits_head (i j : Bool) (x y : Bits d) :
    hits (Fin.cons i x) (Fin.cons j y) = sign i * sign j + hits x y := by
  simp [hits,Fin.sum_univ_succ]

theorem hits_bound (x y : Bits d) : |hits x y| ≤ d := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hh : ∀ i, |sign (x i)*sign (y i)| = 1 := by
    intro i
    cases x i <;> cases y i <;> norm_num [sign]
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,le_refl]

def shifted (a b u : ℝ) (x y : Bits d) := a + b*(u - hits x y)^2

theorem shift_step (a b u : ℝ) (i : Bool) (x y : Bits d) :
    avg (fair Bool) (fun j => shifted a b u (Fin.cons i x) (Fin.cons j y)) =
      shifted (a+b) b u x y := by
  rw [avg_bit]
  cases i <;> simp [shifted,hits_head,sign] <;> ring

theorem shift_fair (a b u : ℝ) (x : Bits d) :
    avg (fair _) (fun y => shifted a b u x y) = a+b*(u^2+d) := by
  induction d generalizing a with
  | zero =>
    rw [fair_zero _ x]
    simp [shifted,hits]
  | succ d ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).surjective x
    change avg (fair _) (fun y => shifted a b u (Fin.cons i x) y) = _
    rw [avg_head,avg_swap]
    simp only [shift_step,ih,Nat.cast_add,Nat.cast_one]
    ring

theorem shift_fair_left (a b u : ℝ) (y : Bits d) :
    avg (fair _) (fun x => shifted a b u x y) = a+b*(u^2+d) := by
  simp only [shifted,hits_comm _ y]
  exact shift_fair a b u y

theorem shift_fair_pair (a b u : ℝ) (i j : Bool) (y : Bits d) :
    avg (fair _) (fun x : Bits d => shifted a b u (Fin.cons i x) (Fin.cons j y)) =
      a+b*((u-sign i*sign j)^2+d) := by
  simp only [shifted,hits_head,← sub_sub]
  exact shift_fair_left a b (u-sign i*sign j) y

end LogRank.Saddle
