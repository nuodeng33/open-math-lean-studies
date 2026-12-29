import HexaForms

namespace HodgeSix

def xy : Form := ⟨1,0,0,0,0,0⟩
def xu : Form := ⟨0,1,0,0,0,0⟩
def xv : Form := ⟨0,0,1,0,0,0⟩
def yu : Form := ⟨0,0,0,1,0,0⟩
def yv : Form := ⟨0,0,0,0,1,0⟩
def uv : Form := ⟨0,0,0,0,0,1⟩

-- Half of the Poincaré square on the second factor, expanded in first-factor order.
def fourier (z : Form) : Form :=
  ⟨-(wedge z xy), -(wedge z yv), wedge z yu, wedge z xv, -(wedge z xu), -(wedge z uv)⟩

def middle (z : Form) := scale (-1) (fourier z)

def pull (s t : ℚ) (z : Form) : Form :=
  ⟨s*s*z.xy,s*t*z.xu,s*t*z.xv,s*t*z.yu,s*t*z.yv,t*t*z.uv⟩

def flip (z : Mark) : Mark := {z with d := -z.d}

theorem dualized (z : Form) :
    middle z = ⟨z.uv,-z.xu,-z.xv,-z.yu,-z.yv,z.xy⟩ := by
  ext <;> simp [middle,fourier,wedge,xy,xu,xv,yu,yv,uv,scale]

theorem fourier_square (z : Form) : middle (middle z) = z := by
  rw [dualized, dualized]
  simp

theorem swap (z : Form) :
    pull 1 (-1) (middle z) = ⟨z.uv,z.xu,z.xv,z.yu,z.yv,z.xy⟩ := by
  rw [dualized]
  ext <;> simp [pull]

theorem pulled (r : ℚ) (z : Mark) :
    pull 2 (-2) (middle (scale r (asForm z))) =
      scale (4*r) (asForm (flip z)) := by
  have h : ∀ a : Form, pull 2 (-2) a = scale 4 (pull 1 (-1) a) := by
    intro a
    ext <;> simp only [scale,pull] <;> ring
  rw [h,swap]
  ext <;> simp only [scale,asForm,flip] <;> ring

theorem normalized (r : ℚ) (z : Mark) :
    scale (1/12) (pull 2 (-2) (middle (scale r (asForm z)))) =
      scale (r/3) (asForm (flip z)) := by
  rw [pulled,scale_scale]
  congr 1
  ring

theorem direct (r : ℚ) (z : Mark) :
    scale (1/3) (scale r (asForm z)) =
      scale (r/3) (asForm z) := by
  rw [scale_scale]
  congr 1
  ring

end HodgeSix
