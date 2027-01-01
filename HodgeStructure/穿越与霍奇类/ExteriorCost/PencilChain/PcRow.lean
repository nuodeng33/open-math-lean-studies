import PcLocal

namespace PencilChain

variable {K H V : Type} [Field K]
variable [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H} {D : ℕ → H →ₗ[K] V}

theorem more (P : ℕ → Module.End K V) (i n : ℕ) (v : V) :
    row P i (n+1) v = P i (row P (i+1) n v) := rfl

theorem less (h : Tubes P U D) (i n : ℕ) (v : V) :
    P i (row P i n v) = row P i n v := by
  cases n
  · exact h.idem i v
  · exact h.idem i _

theorem move (h : Tubes P U D) (j i n : ℕ) (v : V) :
    P j (row P i n v) = row P i n (P j v) := by
  induction n generalizing i with
  | zero => exact h.commute j i v
  | succ n ih =>
    rw [more,more,h.commute,ih]

theorem peel (h : Tubes P U D) (i n : ℕ) (v : V) :
    row P i n (P i v) = row P i n v := by
  rw [← move h,less h]

def depth (P : ℕ → Module.End K V) (U : ℕ → V →ₗ[K] H)
    (D : ℕ → H →ₗ[K] V) (i n : ℕ) : Module.End K H :=
  (U i).comp ((row P i n).comp (D i))

theorem eval (P : ℕ → Module.End K V) (U : ℕ → V →ₗ[K] H)
    (D : ℕ → H →ₗ[K] V) (i n : ℕ) (x : H) :
    depth P U D i n x = U i (row P i n (D i x)) := rfl

end PencilChain
