import HexaSpin

namespace HodgeSix

-- Coordinate values on a decomposable two-vector.
def plane (a b : Row) : Form :=
  ⟨a.a*b.b-a.b*b.a, a.a*b.c-a.c*b.a, a.a*b.d-a.d*b.a,
   a.b*b.c-a.c*b.b, a.b*b.d-a.d*b.b, a.c*b.d-a.d*b.c⟩

def fifth (a b : Row) : ℚ := a.a*b.b-a.b*b.a-a.c*b.d+a.d*b.c

def sq5 (a b c d : Row) : ℚ :=
  -2 * (fifth a c * fifth b d - fifth a d * fifth b c)

-- The second block has the opposite sign precisely at the d coordinate.
def cross (a b : Form) : ℚ :=
  (a.xy+a.uv)*(b.xy+b.uv)+(a.xu-a.yv)*(b.xu-b.yv)+(a.xv+a.yu)*(b.xv+b.yu)+
  (a.xy-a.uv)*(b.xy-b.uv)-(a.xu+a.yv)*(b.xu+b.yv)-(a.xv-a.yu)*(b.xv-b.yu)

theorem crossing (a b c d : Row) :
    cross (plane a b) (plane c d) = -sq5 a b c d := by
  unfold cross plane sq5 fifth
  ring

def theta := line 1 1 0 0
def firstRe : Form := ⟨0,1,0,0,-1,0⟩
def firstIm : Form := ⟨0,0,1,1,0,0⟩
def d0 := line 1 (-1) 0 0
def d1 := line 0 0 0 1
def d2 := line 0 0 1 0
def volumeSum :=
  (wedge theta theta + wedge firstRe firstRe + wedge firstIm firstIm -
   wedge d0 d0 - wedge d1 d1 - wedge d2 d2)/2

theorem sixVolume : volumeSum = 6 := by
  norm_num [volumeSum,wedge,theta,line,firstRe,firstIm,d0,d1,d2]

def inverseImage (u v : ℚ) (a b c d : Row) : ℚ :=
  volumeSum * (u+v) + cross (plane a b) (plane c d) - sq5 a b c d/2

theorem spinSeven (u v : ℚ) (a b c d : Row) :
    inverseImage u v a b c d = 6*(u+v) - 3/2 * sq5 a b c d := by
  rw [inverseImage, sixVolume, crossing]
  ring

def qLetters (a : Row) : Row := ⟨a.a,-a.d,a.c,a.b⟩

theorem gammaFive (l r : Row) :
    product (qLetters l) (g2 false (j (qLetters r))) = fifth l r := by
  rw [j_action]
  simp [product,qLetters,g2,fifth]
  ring

end HodgeSix
