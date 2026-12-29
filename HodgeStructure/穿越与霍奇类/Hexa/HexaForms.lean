import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace HodgeSix

structure Form where
  xy : ℚ
  xu : ℚ
  xv : ℚ
  yu : ℚ
  yv : ℚ
  uv : ℚ
  deriving DecidableEq

structure Mark where
  h : ℚ
  re : ℚ
  im : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  deriving DecidableEq

@[ext] theorem form_ext {u v : Form} (h : u.xy = v.xy) (a : u.xu = v.xu)
    (b : u.xv = v.xv) (c : u.yu = v.yu) (d : u.yv = v.yv)
    (e : u.uv = v.uv) : u = v := by
  cases u
  cases v
  simp_all

def scale (r : ℚ) (u : Form) : Form :=
  ⟨r*u.xy,r*u.xu,r*u.xv,r*u.yu,r*u.yv,r*u.uv⟩

def wedge (a b : Form) : ℚ :=
  a.xy*b.uv + a.uv*b.xy - a.xu*b.yv - a.yv*b.xu + a.xv*b.yu + a.yu*b.xv

def asForm (a : Mark) : Form :=
  ⟨a.h+a.d, a.re+a.e, a.im+a.f, a.im-a.f, -a.re+a.e, a.h-a.d⟩

def asMark (b : Form) : Mark :=
  ⟨(b.xy+b.uv)/2, (b.xu-b.yv)/2, (b.xv+b.yu)/2,
   (b.xy-b.uv)/2, (b.xu+b.yv)/2, (b.xv-b.yu)/2⟩

def pairing (a b : Mark) : ℚ :=
  2*(a.h*b.h+a.re*b.re+a.im*b.im-a.d*b.d-a.e*b.e-a.f*b.f)

theorem read_back (a : Mark) : asMark (asForm a) = a := by
  cases a
  simp only [asForm, asMark, Mark.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem full (a : Form) : asForm (asMark a) = a := by
  ext <;> simp only [asForm,asMark] <;> ring

theorem intersection (a b : Mark) :
    wedge (asForm a) (asForm b) = pairing a b := by
  unfold wedge asForm pairing
  ring

theorem coordinates (a b : Mark) (h : asForm a = asForm b) : a = b := by
  rw [← read_back a, h, read_back]

theorem scale_scale (r t : ℚ) (a : Form) :
    scale r (scale t a) = scale (r*t) a := by
  ext <;> simp only [scale] <;> ring

end HodgeSix
