import HexaMatch

namespace HodgeSix

structure Row where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

def g0 (r : Row) : Row := ⟨r.b,-r.a,r.d,-r.c⟩
def g1 (r : Row) : Row := ⟨r.c,-r.d,-r.a,r.b⟩
def g2 (isOdd : Bool) (r : Row) : Row :=
  if isOdd then ⟨-r.a,r.b,r.c,-r.d⟩ else ⟨r.a,-r.b,-r.c,r.d⟩
def g3 (r : Row) : Row := ⟨r.b,r.a,r.d,r.c⟩
def g4 (r : Row) : Row := ⟨r.c,-r.d,r.a,-r.b⟩

def j (r : Row) : Row :=
  let q := g0 (g1 r)
  ⟨-q.a,-q.b,-q.c,-q.d⟩
theorem j_action (r : Row) : j r = ⟨r.d,r.c,-r.b,-r.a⟩ := by
  simp [j,g0,g1]

def product (l r : Row) := l.a*r.a+l.b*r.b+l.c*r.c+l.d*r.d

def action (z : Mark) (l r : Row) (b : Block) :=
  z.h*product l (j r) + z.re*product l (g0 (j r)) + z.im*product l (g1 (j r)) +
  z.d*product l (g2 (odd b) (j r)) +
  z.e*product l (g3 (j r)) + z.f*product l (g4 (j r))

def fromFour (p : Form) (l r : Row) :=
  onPairs p l.a l.d l.c (-l.b) r.a r.d r.c (-r.b)

theorem basisMatch (z : Mark) (l r : Row) (b : Block) :
    fromFour (place z b) l r = action z l r b := by
  simp only [fromFour,onPairs,place,action,j_action,g0,g1,g2,g3,g4,product]
  cases odd b <;> simp [flip,asForm] <;> ring

theorem pairing_scale (q : ℚ) (p : Form) (l r : Row) :
    fromFour (scale q p) l r = q * fromFour p l r := by
  simp only [fromFour,onPairs,scale]
  ring

theorem actual (R : ℚ) (z : Mark) (l r : Row) (b : Block) :
    fromFour (scale R (scale (1/rawRank b) (rawBlock z b))) l r =
      (-2*R) * action z l r b := by
  rw [fullOutput, pairing_scale, basisMatch]

def zeroPlane : Mark := ⟨1,0,0,1,0,0⟩
def hPlane : Mark := ⟨1,0,0,0,0,0⟩

theorem sameSquare (v w : Mark) (b : Block) :
    wedge (place v b) (place v b) = wedge (place w b) (place w b) ↔
       pairing v v = pairing w w := by
  rw [isometric,isometric]

theorem nonzero_volume_gap (b : Block) :
    wedge (place zeroPlane b) (place zeroPlane b) = 0 ∧
    wedge (place hPlane b) (place hPlane b) = 2 := by
  rw [isometric,isometric]
  norm_num [pairing,zeroPlane,hPlane]

end HodgeSix
