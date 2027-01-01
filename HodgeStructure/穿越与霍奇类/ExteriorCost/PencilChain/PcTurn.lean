import PcRow

namespace PencilChain

variable {K H V : Type} [Field K]
variable [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H} {D : ℕ → H →ₗ[K] V}

theorem start (h : Tubes P U D) (i : ℕ) :
    depth P U D i 0 = prod U D i := by
  ext x
  exact h.out i (D i x)

theorem double (h : Tubes P U D) (i n : ℕ) :
    prod U D i * depth P U D (i+1) n * prod U D i = -depth P U D i (n+1) := by
  ext x
  change U i (D i (U (i+1) (row P (i+1) n (D (i+1) (U i (D i x)))))) =
    - U i (row P i (n+1) (D i x))
  rw [h.back,h.into,peel h,h.front,less h,map_neg,more]

theorem twoSteps (h : Tubes P U D) (i n : ℕ) :
    let A := prod U D i
    com A (com A (depth P U D (i+1) n)) = (2:K) • depth P U D i (n+1) := by
  dsimp only
  rw [com_sq _ _ (square h i),double h,smul_neg,neg_neg]

end PencilChain
