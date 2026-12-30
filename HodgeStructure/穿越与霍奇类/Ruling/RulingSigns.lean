import RulingKernel

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {G : Type*} [AddCommGroup G]

structure DoubleCover (G : Type*) [AddCommGroup G] extends Phase G where
  t : G
  odd : eval t = -1

variable (c : DoubleCover G)

abbrev EvenSide := {x : G // c.eval x = 1}

theorem flip_phase (x : G) : c.eval (c.t-x) = - c.eval x := by
  rw [sub_eq_add_neg,c.pair,phase_neg,c.odd,neg_one_mul]

def decode (x : G) : EvenSide c × Bool :=
  if h : c.eval x = 1 then (⟨x,h⟩,false)
  else (⟨c.t-x,by rw [flip_phase,(Int.units_eq_one_or _).resolve_left h,neg_neg]⟩,true)

def label : (EvenSide c × Bool) ≃ G where
  toFun p := if p.2 then c.t - p.1.1 else p.1.1
  invFun := decode c
  left_inv p := by
    rcases p with ⟨a, _|_⟩
    · simp [decode,a.property]
    · simp [decode,flip_phase,a.property]
  right_inv x := by
    unfold decode
    split <;> simp

theorem label_phase (a : EvenSide c) (b : Bool) :
    c.eval (label c (a,b)) = if b then -1 else 1 := by
  cases b <;> simp [label,flip_phase,a.property]

theorem label_flip (a : EvenSide c) (b : Bool) :
    label c (a,!b) = c.t - label c (a,b) := by
  cases b <;> simp [label]

theorem card_half [Fintype G] : Fintype.card (EvenSide c) * 2 = Fintype.card G := by
  simpa [Fintype.card_prod] using Fintype.card_congr (label c)

def cyclic (n : ℕ) [NeZero (2*n)] : DoubleCover (ZMod (2*n)) where
  eval a := (-1 : ℤˣ)^a.val
  pair x y := by
    rw [← pow_add]
    by_cases h : x.val + y.val < 2*n
    · rw [ZMod.val_add_of_lt h]
    · have hw : (-1 : ℤˣ)^(2*n) = 1 := by
        rw [pow_mul, sq,Int.units_mul_self, one_pow]
      conv_rhs => rw [← Nat.sub_add_cancel (not_lt.mp h),pow_add,hw,mul_one]
      rw [ZMod.val_add_of_le (not_lt.mp h)]
  t := 1
  odd := by
    have hn := NeZero.ne (2*n)
    have : Fact (1 < 2*n) := ⟨by omega⟩
    rw [ZMod.val_one,pow_one]

end
end RulingTrace
