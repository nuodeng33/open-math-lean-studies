import KSFullRows

namespace KSFull

/-- The three matrices in the cross terms are M₁Mᵢ for i = 1,2,3.
The fourth is an alternating invariant; its square is a decomposable
correction in degree four. -/
def h0 (p : I) := delta p.1 p.2

def h1 (p : I) : ℤ :=
  ![![0,1,0,0],![-1,0,0,0],![0,0,0,-1],![0,0,1,0]] p.1 p.2

def h2 (p : I) : ℤ :=
  ![![0,0,1,0],![0,0,0,1],![-1,0,0,0],![0,-1,0,0]] p.1 p.2

def h3 (p : I) : ℤ :=
  ![![0,0,0,1],![0,0,-1,0],![0,1,0,0],![-1,0,0,0]] p.1 p.2

def cross (p q : I) : ℤ :=
  2816 * delta p.1 q.1 * delta p.2 q.2 +
  1408 * (h0 p * h0 q + h1 p * h1 q + h2 p * h2 q) - 384 * h3 p * h3 q

set_option maxRecDepth 12000
set_option maxHeartbeats 15000000

theorem mean0 : ∀ i j : R, linear (i,j) = 0 := by decide +kernel

end KSFull
