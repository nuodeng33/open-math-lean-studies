import Mathlib.Tactic.Ring

namespace TangentGrid

variable {R : Type*} [CommRing R] (q g k l t : R)

def quartic := k^2-g*l+q*l^2

def cubic := l*(t^2-q)-2*k*t+g

theorem disc :
    (l*t-k)^2-l*cubic q g k l t=quartic q g k l := by
  unfold cubic quartic
  ring

theorem normLines : (g-2*k*t)*(g+2*k*t)=g^2-4*q*k^2-4*k^2*(t^2-q) := by
  ring

theorem grid (ht : t^2=q) :
    (g-2*k*t)*(g+2*k*t)=g^2-4*q*k^2 ∧ cubic q g k l t=g-2*k*t := by
  rw [normLines q g k t,ht]
  unfold cubic
  rw [ht]; constructor <;> ring

theorem scaledQuad (z w a b : R) (hs : k^2*(a^2+b^2)=2*k^2-g*l)
    (hw : w=k*a*b) (ht : l*t=k+w) (hz : l*z=k*(a+b))
    (hn : w^2=quartic q g k l) : l^2*z^2=l^2*(t^2-q) := by
  calc
    l^2*z^2 = (l*z)^2 := by ring
    _ = k^2*(a^2+b^2)+2*k*(k*a*b) := by rw [hz]; ring
    _ = 2*k^2-g*l+2*k*w := by rw [hs,hw]
    _ = (k+w)^2 - l^2*q := by
      rw [show (k+w)^2=k^2+2*k*w+w^2 by ring, hn]
      unfold quartic; ring
    _ = l^2*(t^2-q) := by rw [← ht]; ring

theorem full {K : Type*} [Field K] (Q G H L T Z W a b : K)
    (hl : L≠0) (hs : H^2*(a^2+b^2)=2*H^2-G*L)
    (hw : W=H*a*b) (ht : L*T=H+W) (hz : L*Z=H*(a+b))
    (hn : W^2=quartic Q G H L) : Z^2=T^2-Q ∧ cubic Q G H L T=0 := by
  have hd := disc Q G H L T
  rw [ht,add_sub_cancel_left,hn] at hd
  have hc : L*cubic Q G H L T=0 := by
    exact sub_eq_self.mp hd
  exact ⟨mul_left_cancel₀ (pow_ne_zero 2 hl) (scaledQuad Q G H L T Z W a b hs hw ht hz hn),
    (mul_eq_zero.mp hc).resolve_left hl⟩

end TangentGrid