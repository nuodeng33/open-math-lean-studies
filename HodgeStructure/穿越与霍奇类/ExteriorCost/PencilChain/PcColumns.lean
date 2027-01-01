import PcAdjacent

namespace PencilChain
variable {V H J : Type} {K : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H}
variable {T : ℕ → H →ₗ[K] V} {R : ℕ → Module.End K V}

def insert (i j : ℕ) (v : V) : V := if j=i ∨ j=i+1 then v else 0

structure Chart (P : ℕ → Module.End K V) (U : ℕ → V →ₗ[K] H)
    (T : ℕ → H →ₗ[K] V) (R : ℕ → Module.End K V) : Prop where
  eqn : ∀ i v, ∃ c : V, ∀ j, T j (U i v) = insert i j (P i v) + R j c
  ray : ∀ i v, U i (P i v) = U i v
  cob : ∀ i c, P i (R i c) = P i (R (i+1) c)
  away : ∀ i c, (∀ j, j ≠ i → j ≠ i+1 → R j c = 0) → c = 0
  fill : ∀ i v, P i v = v → ∃ x c, T i x = v + R i c ∧ T (i+1) x = R (i+1) c

def diff (P : ℕ → Module.End K V) (T : ℕ → H →ₗ[K] V)
    (i : ℕ) : H →ₗ[K] V := (P i).comp (T i - T (i+1))

theorem read (i : ℕ) (x : H) : diff P T i x = P i (T i x)-P i (T (i+1) x) :=
  map_sub (P i) (T i x) (T (i+1) x)

end PencilChain
