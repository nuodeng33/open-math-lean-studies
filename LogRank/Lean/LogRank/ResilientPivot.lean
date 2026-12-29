module

public import LogRank.ResilientTest

/-! Choose a critical remaining depth for a relative rank loss of one over g. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}

def anchor (r g : ℕ) := Nat.log 2 ((g-4)*r/g)

theorem pivot (hr : 2 ≤ r) (hg : 8 ≤ g) :
    ∃ s : ℕ, 0 < s ∧ s ≤ r ∧ r < 2*s ∧
      (g-4)*(s-1) < g*2^anchor r g ∧ g*2^anchor r g ≤ (g-4)*s := by
  have hp : 0 < g-4 := by omega
  have hg' : 0 < g := by omega
  let v := (g-4)*r/g
  have hv : 0 < v := Nat.div_pos (by
    have := Nat.mul_le_mul_left (g-4) hr
    omega) hg'
  let w := 2^anchor r g
  have hw : 0 < w := Nat.two_pow_pos _
  have hl : g*w ≤ (g-4)*r := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hg').mp (Nat.pow_log_le_self 2 hv.ne')
  have hu : (g-4)*r < (2*w)*g := by
    apply (Nat.div_lt_iff_lt_mul hg').mp
    unfold w
    rw [← pow_succ']
    exact lt_two_height _
  let s := (g*w-1)/(g-4)+1
  have hs : (g-4)*(s-1) ≤ g*w-1 := Nat.mul_div_le _ _
  have hx : 0 < g*w := Nat.mul_pos hg' hw
  have hy : g*w-1 < s*(g-4) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  rw [mul_comm s] at hy
  refine ⟨s,Nat.succ_pos _,?_,?_,by unfold w at *;omega,by unfold w at *;omega⟩
  · apply Nat.le_of_not_gt
    intro he
    have ht := Nat.mul_le_mul_left (g-4) (show r ≤ s-1 by omega)
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := g-4)
    apply hu.trans_le
    rw [mul_assoc,mul_comm w,mul_left_comm (g-4)]
    exact Nat.mul_le_mul_left _ (by omega)

end LogRank.Resilient
