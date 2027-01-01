import HpRay

namespace HiggsPower

variable {K : Type*} [Field K] [CharZero K]

def news (i a d : K) := (a^4 + 6*a^2 + 8*i*a - 3 - d^2)/4
def slot (a d : K) := (d+3+a^2)/2 - 1

theorem seed (i a d : K) (hi : i^2 = -1) :
    let X := slot a d
    let y := i + (X+1)*a
    y^2 = X^3 + news i a d*(X+1) := by
  unfold slot news
  dsimp only
  linear_combination hi

omit [CharZero K] in
theorem unfoldShift (i u : K) (hi : i^2 = -1) :
    (u+i)^4 + 6*(u+i)^2 + 8*i*(u+i) - 3 =
        u^4+4*i*u^3+16*i*u-16 := by
  linear_combination (i^2 + 4*i*u+6*u^2+13)*hi

theorem freshPoint (i s V u : K) (hi : i^2 = -1) (hs : s^2=2)
    (v : V^2=4*s) (hz : V≠0) (e : s≠0) :
    news i (u+i) (2*i/V*u^2+V*u+8*i/V) =
     -4+2*s+(1+1/s)/4*u^4 := by
  rw [news, unfoldShift i u hi]
  field_simp
  ring_nf
  rw [hi,show V^4=(V^2)^2 by ring,v,show (4*s)^2=32 by linear_combination 16*hs,hs]
  ring

end HiggsPower
