import PcBasic

namespace PencilChain

variable {K H V : Type} [Field K]
variable [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]

structure Tubes (P : ℕ → Module.End K V)
    (U : ℕ → V →ₗ[K] H) (D : ℕ → H →ₗ[K] V) : Prop where
  idem : ∀ i v, P i (P i v) = P i v
  commute : ∀ i j v, P i (P j v) = P j (P i v)
  out : ∀ i v, U i (P i v) = U i v
  into : ∀ i x, P i (D i x) = D i x
  same : ∀ i v, D i (U i v) = 0
  front : ∀ i v, D i (U (i+1) v) = -P i (P (i+1) v)
  back : ∀ i v, D (i+1) (U i v) = P (i+1) (P i v)

variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H} {D : ℕ → H →ₗ[K] V}

theorem square (h : Tubes P U D) (i : ℕ) :
    prod U D i * prod U D i = 0 := by
  ext x
  change U i (D i (U i (D i x))) = 0
  rw [h.same,map_zero]

def row (P : ℕ → Module.End K V) (i : ℕ) : ℕ → Module.End K V
  | 0 => P i
  | n+1 => (P i).comp (row P (i+1) n)

end PencilChain
