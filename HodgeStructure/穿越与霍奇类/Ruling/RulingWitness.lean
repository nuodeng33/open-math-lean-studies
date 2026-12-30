import RulingShift

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} {G : Type*} [AddCommGroup G] (c : DoubleCover G)

variable [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def totalSign (I : Type*) [Fintype I] (c : DoubleCover G) :
    Phase (Blocks I c → G) where
  eval d := ∏ i, c.eval (d i)
  pair x y := by simp [c.pair, Finset.prod_mul_distrib]

def traceTable (I : Type*) [Fintype I] [DecidableEq I] (c : DoubleCover G) :
    Wds I c → ℤ :=
  sweep (totalSign I c) (action c) (delta (origin I c))

theorem term (d : Blocks I c → G) :
    ((totalSign I c).eval d : ℤ) * delta (origin I c) (action c d (marker I c)) =
      if Function.Bijective (order c d) then 1 else 0 := by
  rw [marker_image]
  have hh := pair_sum (origin I c) (order c d) (fun i => turns c (d i))
  simp only [turn_sign] at hh
  exact hh

theorem witness :
    0 < traceTable I c (marker I c) := by
  unfold traceTable sweep
  apply Finset.sum_pos'
  · intro i _
    rw [term]
    split <;> omega
  · let d := fun x : Blocks I c => label c (x.2,false)
    have he : order c d = id := by
      ext p <;> simp [order,d]
    refine ⟨d,Finset.mem_univ _, ?_⟩
    rw [term,he,ite_eq_left Function.bijective_id]
    exact zero_lt_one

theorem peak :
    0 < ∑ y, delta (origin I c) y * traceTable I c y :=
  positive (totalSign I c) (action c) (shift_add c)
    (delta (origin I c)) (witness (I := I) c).ne'

theorem unit_reading :
    ∃ m : ℤ, 0 < m ∧ ∀ w, alternate (traceTable I c) w = delta (origin I c) w * m :=
  ⟨_,peak (I := I) c,extract (origin I c) _⟩

end
end RulingTrace
