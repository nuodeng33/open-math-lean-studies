import SwMirror

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}
variable {S T : Set (Module.End K V)}
variable {R : Type} [Ring R] [Algebra K R]
variable {p q : R →ₗ[K] Module.End K V}
variable {I J : Submodule K R} {r s : R}

theorem reflected (d : Mirror I J p q S T) (u : r ∈ I) (v : s ∈ J)
    (c : Commute (p r) (p s)) (i j : ℕ) :
    q (r^i*s^j) = (-1:Module.End K V)^(i+j) * (p r^i*p s^j) := by
  have g : Commute ((p s)^j) ((-1:Module.End K V)^i) :=
    ((Commute.one_right _).neg_right.pow_right i)
  rw [d.rev,pal d (d.l _ u).2,pal d (d.r _ v).2,mul_assoc,← mul_assoc (p s^j),
    g.eq,mul_assoc ((-1:Module.End K V)^i),← (c.pow_pow i j).eq,← mul_assoc,
    ← pow_add,Nat.add_comm j i]

theorem signs (n : ℕ) : (-1:Module.End K V)^n =
    if n%2=0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,ih]
    split
    · rw [ite_eq_right (by omega),one_mul]
    · rw [ite_eq_left (by omega),neg_mul_neg,one_mul]

end ScaleWords
