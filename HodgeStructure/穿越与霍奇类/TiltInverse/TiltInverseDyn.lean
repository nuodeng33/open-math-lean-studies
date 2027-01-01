import TiltInverseDiff

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {D : Module.End ℚ V} {d : ℕ → V}

theorem first_zero (h : Simple D d) {w : ℕ} (u : d (w+1)=0) (t : d (w+2)=0) :
    (D^(w+2)) (d 0) = 0 := by
  have z : (D^(w+1)) (diff D d 0) = 0 := by
    rw [← diff_geometric h, diff, t,u,map_zero,sub_zero]
  have q := expand h (w+1)
  rw [t,z,smul_zero,add_zero] at q
  exact q.symm

theorem next_zero (h : Simple D d) {w : ℕ} (u : d (w+1)=0) (h0 : d 0=0) :
    (D^w) (d 1) = 0 := by
  have q := expand h w
  rw [u,h0,map_zero,zero_add,diff,Nat.zero_add,h0,map_zero,sub_zero] at q
  have hne : (w:ℚ)+1 ≠ 0 := by positivity
  exact (smul_eq_zero.mp q.symm).resolve_left hne

def Sees (D : Module.End ℚ V) (w : ℕ) (x : V) : Prop :=
  (D^w) x = 0 → x = 0

end TiltInverse
