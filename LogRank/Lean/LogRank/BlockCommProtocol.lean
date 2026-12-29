module

public import LogRank.BlockCommPortfolio

/-! A deterministic communication bound linear in the price of the quadratic split at fixed rank height. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockComm

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad ColumnCost
variable {s t l α β ρ γ : ℝ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def time (r h k q : ℕ) := spend (q+1) 8 (bits h k) (height r+q+4)

def bound (r h k q : ℕ) := Cascade.price r (8*time r h k q + 3) 0

theorem Available.small (ha : Available f h k q) (hk : 0 < k) (r : ℕ) :
    Small f (8*time r h k q) (2*(r+1)) := by
  refine ⟨q+1,8,bits h k,height r+q+4,by decide,by omega,?_,?_,ha.pay hk⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul_left _ ((lt_two_height r).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact Nat.le_mul_of_pos_left _ (by decide : 0 < 8)

def OnAll (f : X → Y → Bool) (h k q : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
    Available g h k q ∨ Available (Function.swap g) h k q

theorem protocol (hr : (commMatrix f).rank ≤ r) (hk : 0 < k)
    (ha : OnAll f h k q) : detCommComplexity f ≤ bound r h k q :=
  ColumnCost.protocol hr (Nat.succ_pos r) (j := 0) (p := time r h k q)
    (by simp; omega) fun l e => (ha l e).imp
      (fun h => h.small hk r) (fun h => h.small hk r)

end LogRank.BlockComm
