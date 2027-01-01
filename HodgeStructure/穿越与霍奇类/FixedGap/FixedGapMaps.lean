import FixedGapMultiplicity

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] {α β ι : Type*}
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

structure Pair (G : Matrix α α K) (H : Matrix β β K) (r : K) where
  B : Matrix β α K
  C : Matrix β α K
  F : Matrix α β K
  T : Matrix α β K
  ba : Bᵀ * H = G * F
  ca : Cᵀ * H = G * T
  bg : Fᵀ * G = H * B
  cg : Tᵀ * G = H * C
  bs : F * B = r • (1 : Matrix α α K)
  cs : T * C = r • (1 : Matrix α α K)
  bt : B * F = r • (1 : Matrix β β K)
  ct : C * T = r • (1 : Matrix β β K)

variable {G : Matrix α α K} {H : Matrix β β K} {r : K} (P : Pair G H r)

def diff := (P.F-P.T)*(P.B-P.C)
def left := P.F*P.C
def right := P.T*P.B

end FixedGap
