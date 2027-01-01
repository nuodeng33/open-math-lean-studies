import RootGateBlock
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

namespace KSRootGate

variable {k V R : Type} [Field k] [AddCommGroup V] [Module k V]

def reflect (x w : V) (q : V →ₗ[k] k) : V := x + q x • w

theorem moves (x w : V) (q : V →ₗ[k] k) (norm : q w = -2) :
    q (reflect x w q) = -q x := by
  simp only [reflect, map_add, map_smul, smul_eq_mul,norm]
  ring

theorem back (x w : V) (q : V →ₗ[k] k) (norm : q w = -2) :
    reflect (reflect x w q) w q = x := by
  unfold reflect
  rw [show q (x + q x • w) = -q x from moves x w q norm,neg_smul]
  abel

variable [Ring R] [Algebra k R]
theorem update (x w : V) (q : V →ₗ[k] k) (h : V →ₗ[k] R) (y : R)
    {c : k} (cs : c ≠ 0) :
    y+h x-(c*q x) • (-(c⁻¹ • h w)) = y+h (reflect x w q) := by
  rw [smul_neg,smul_smul,mul_comm c, mul_assoc, mul_inv_cancel₀ cs, mul_one,
      sub_neg_eq_add, reflect,map_add,map_smul,add_assoc]

end KSRootGate