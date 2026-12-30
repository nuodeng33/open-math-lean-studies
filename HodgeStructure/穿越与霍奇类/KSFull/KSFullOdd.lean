import KSFullSlots

namespace KSFull
open NineTable Finset

/-- A channel of the alternating determinant, at the actual scale. -/
def low3 (a b c : Affine) (y : Row) : ℤ :=
   (arr a.t b.t c.t (linearRow (fun i => 4*y i) basis)).det

def pick (y : Row) (x : Affine) : Fin 5 → ℤ :=
  Fin.cons (∑ j, entry x.x j * y j) (entry x.t)

def low5 (a b c d e : Affine) (x : Row) : ℤ :=
  (Matrix.of ![pick x a,pick x b,pick x c,pick x d,pick x e]).det

theorem coeff3 (a b c : Affine) (y : Row) :
    low3 a b c y = 4 * (∑ i, hy a b c i * y i) := by
  rw [low3,detArr,slot_d,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold hy
  ring

set_option maxHeartbeats 1200000

theorem coeff5 (a b c d e : Affine) (x : Row) :
    low5 a b c d e x = ∑ i, hx a b c d e i * x i := by
  let t (u : Affine) := ∑ j, entry u.x j * x j
  let G : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![pick x a,pick x b,pick x c,pick x d,pick x e]
  let V : Fin 5 → Q4 := ![arr b.t c.t d.t e.t, arr a.t c.t d.t e.t, arr a.t b.t d.t e.t,
             arr a.t b.t c.t e.t, arr a.t b.t c.t d.t]
  have h : ∀ i : Fin 5, G.submatrix i.succAbove Fin.succ = V i := by
    intro i
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  change G.det = _
  rw [Matrix.det_succ_column_zero]
  simp_rw [h]
  rw [Fin.sum_univ_five]
  change (-1:ℤ)^0*t a*(arr b.t c.t d.t e.t).det +
        (-1:ℤ)^1*t b*(arr a.t c.t d.t e.t).det +
        (-1:ℤ)^2*t c*(arr a.t b.t d.t e.t).det +
        (-1:ℤ)^3*t d*(arr a.t b.t c.t e.t).det +
        (-1:ℤ)^4*t e*(arr a.t b.t c.t d.t).det = _
  simp only [t, detArr, hx, mul_sum,sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

def byChannel (f : Row → ℤ) (s : R → W → Row) (u : W) : Vec4 :=
  ⟨f (s 0 u), f (s 1 u), f (s 2 u), f (s 3 u)⟩

def fourLinear (f : W → Vec4) (a b c d : W) : ℤ :=
  (arr (f a) (f b) (f c) (f d)).det

def dy (v : Vec4) : Vec4 := ⟨4*v.b,-4*v.a,-4*v.d,4*v.c⟩

theorem flipY (a b c d : Vec4) :
    det (dy a) (dy b) (dy c) (dy d) = 4^4 * det a b c d := by
  unfold det dy
  ring

theorem byY (a b c : Affine) (u : W) :
    byChannel (low3 a b c) svY u = dy (linearRow (hy a b c) u.2) := by
  simp [byChannel,coeff3,svY,dy,linearRow]

theorem byX (a b c d e : Affine) (u : W) :
    byChannel (low5 a b c d e) sv u = linearRow (hx a b c d e) u.1 := by
  simp [byChannel,coeff5,sv,entry,linearRow]

end KSFull
