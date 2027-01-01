import TiltInverseReadback

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {D : Module.End ℚ V} {d : ℕ → V}

def diff (D : Module.End ℚ V) (d : ℕ → V) (i : ℕ) := d (i+1) - D (d i)

def Simple (D : Module.End ℚ V) (d : ℕ → V) :=
  ∀ i, diff D d (i+1) = D (diff D d i)

theorem diff_geometric (h : Simple D d) (i : ℕ) :
    diff D d i = (D^i) (diff D d 0) := by
  induction i with
  | zero => rw [pow_zero,one_apply_eq_self]
  | succ i ih => rw [h,ih,pow_succ',mul_apply_eq_comp]

theorem expand (h : Simple D d) (i : ℕ) :
    d (i+1) = (D^(i+1)) (d 0) + ((i : ℚ)+1) • (D^i) (diff D d 0) := by
  induction i with
  | zero =>
    simp [diff]
  | succ i ih =>
    have q := diff_geometric h (i+1)
    unfold diff at q
    rw [ih,map_add,map_smul,← mul_apply_eq_comp,← pow_succ',← mul_apply_eq_comp,← pow_succ'] at q
    rw [sub_eq_iff_eq_add.mp q,Nat.cast_succ]
    unfold diff
    module

end TiltInverse
