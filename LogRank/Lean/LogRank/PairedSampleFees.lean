module

public import LogRank.PairedSamplePrepare

/-! Account for the initially exposed rows, columns and all new labels of the tree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

structure Size (a r n m : ℕ) : Prop where
  min : 4 ≤ n
  hi : n ≤ a
  tiny : 16*r ≤ 2^n
  sample : m ≤ 2^n
  large : 3*2^n ≤ 4*m

theorem fees (q : Size a r (t+1) m) (hi : u ≤ r) (hk : g ≤ 2^t)
    (hb : b ≤ 3*a+5+a*m) :
    u+g+reads t g < m ∧
      b+(t+1+1+(t+1)*u)+(t+1+1+(t+1)*g)+bill (t+1) t g ≤
        (14*a+18)*(m-(u+g+reads t g)) := by
  obtain ⟨ht,ha,hr,hm,hl⟩ := q
  rw [pow_succ] at hr hm hl
  have hs : 8 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ t)
  have he : 3*2^t ≤ 8*(m-(u+g+reads t g)) := by unfold reads;omega
  have h₁ := Nat.mul_le_mul_left (14*a+18) he
  have h₃ := Nat.mul_le_mul_left a hm
  have h₄ := Nat.mul_le_mul_left (t+1) (show 8*u ≤ 2^t by omega)
  have h₅ := Nat.mul_le_mul_right (2^t) ha
  have h₆ := Nat.mul_le_mul_right (5*a+9) hs
  have he' : bill (t+1) t g + (t+1)*g ≤ (2*(t+1)+4)*2^t := by
    have hh : reads t g+g = 2^t := Nat.sub_add_cancel hk
    unfold bill
    rw [add_assoc _ ((t+1)*_),← mul_add,hh]
    exact (Nat.add_le_add_right (Nat.add_le_add_left
      (show 5*(2^t-1)-2*t ≤ 5*2^t by omega) _) _).trans_eq (by ring)
  exact ⟨by omega, by nlinarith only [hb,h₁,h₃,h₄,h₅,h₆,he',ha,hs]⟩

end LogRank.PairedSample
