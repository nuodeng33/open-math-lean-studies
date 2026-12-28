module

public import LogRank.BlockAlphabet

/-! The two inverse Walsh transforms are supported on the two gadget colours. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


def multiplier (s : Letter) (p : Prop) [Decidable p] : ℝ :=
  base s * if p then tilt s else 1

theorem quiet_kernel (x y : Letter) (h : apart x y) :
    ∑ s, base s * (atom s x * atom s y) = 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [apart,Fintype.sum_prod_type,atom,wave,base,quiet] at *

theorem active_kernel (x y : Letter) (h : ¬apart x y) :
    ∑ s, (base s * tilt s) * (atom s x * atom s y) = 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [apart,Fintype.sum_prod_type,atom,wave,base,tilt,quiet] at *

theorem kernel_support (x y : Letter) {p : Prop} [Decidable p]
    (h : (∑ s, multiplier s p * (atom s x * atom s y)) ≠ 0) :
    apart x y ↔ p := by
  by_cases hp : p
  · refine iff_of_true ?_ hp
    by_contra hf
    apply h
    simpa only [multiplier,ite_eq_left hp] using active_kernel x y hf
  refine iff_of_false ?_ hp
  intro ht
  apply h
  simpa only [multiplier,ite_eq_right hp,mul_one] using quiet_kernel x y ht

end LogRank.BlockLift
