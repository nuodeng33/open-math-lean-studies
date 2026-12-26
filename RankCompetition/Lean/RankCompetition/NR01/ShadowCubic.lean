module

public import RankCompetition.NR01.ShadowRoots

/-!
# A cubic conjugate for two polygon sides and a chord
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}


private theorem pair_identity {L T B C u v z : ℂ}
    (hz : z ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (h : L*T = z*B*C)
    (h3 : (L^3-3*z*L)*(T^3-3*(z*u*v)*T) = z^3*(B^3-3*u*B)*(C^3-3*v*C)) :
    (u*L^2 - z*B^2) * (v*L^2 - z*C^2) = 0 := by
  have e : (L^2-3*z)*(T^2-3*(z*u*v)) = z^2*(B^2-3*u)*(C^2-3*v) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hz hb) hc)
    linear_combination h3 - ((L^2-3*z)*(T^2-3*(z*u*v))) * h
  have e' : u*v*L^2 + T^2 = z*(v*B^2 + u*C^2) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hz)
    linear_combination (L*T+z*B*C)*h - e
  linear_combination L^2 * e' - (L*T+z*B*C)*h

private theorem product_test {a b x y z : ℂ}
    (hz : z ≠ 0) (hb : a+b ≠ 0) (hc : x+y ≠ 0)
    (h : (1+z)*(x*y+z*a*b) = z*(a+b)*(x+y))
    (h3 : (1+z^3)*(x^3*y^3+z^3*a^3*b^3) = z^3*(a^3+b^3)*(x^3+y^3)) :
    ((a-z*b)*(b-z*a))*((x-z*y)*(y-z*x)) = 0 := by
  have eq (u v : ℂ) : (u+v)^3 - 3*(u*v)*(u+v) = u^3+v^3 := by ring
  have h' : ((1+z)^3-3*z*(1+z)) * ((x*y+z*a*b)^3-3*(z*(a*b)*(x*y))*(x*y+z*a*b)) =
      z^3*((a+b)^3-3*(a*b)*(a+b))*((x+y)^3-3*(x*y)*(x+y)) := by
    rw [eq a b,eq x y]
    rw [show z*(a*b)*(x*y) = x*y*(z*a*b) by ring,eq (x*y) (z*a*b)]
    rw [show (1+z)^3-3*z*(1+z) = 1+z^3 by ring, mul_pow,mul_pow,mul_pow]
    exact h3
  have he := pair_identity hz hb hc h h'
  linear_combination he

theorem equation {a b x y z : ℂ} (hne : b ≠ a)
    (h : chordDet a (z*a) b (z*b) x y = 0) :
    (1+z)*(x*y+z*a*b) = z*(a+b)*(x+y) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold chordDet at h
  linear_combination h

theorem unit_cube_inj (hn : Nat.Coprime 3 n) {a b : ℂ}
    (ha : a ^ n = 1) (hb : b ^ n = 1) (e : a^3 = b^3) : a = b := by
  have hp : n ≠ 0 := fun h => (by decide : ¬ Nat.Coprime 3 0) (h ▸ hn)
  let : NeZero n := ⟨hp⟩
  have hζ := Complex.isPrimitiveRoot_exp n hp
  obtain ⟨i,hi,rfl⟩ := hζ.eq_pow_of_pow_eq_one ha
  obtain ⟨j,hj,rfl⟩ := hζ.eq_pow_of_pow_eq_one hb
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul,pow_mul] at e
  rw [(hζ.pow_of_coprime 3 hn).pow_inj hi hj e]

theorem third_chord (hn : 0 < n) (hc : Nat.Coprime 3 n) {a b x y z : ℂ}
    (ha : a ^ n = 1) (hb : b ^ n = 1) (hx : x ^ n = 1) (hy : y ^ n = 1) (hz : z ^ n = 1)
    (he : b ≠ a) (hf : a ≠ z*b) (hg : b ≠ z*a)
    (hxy : x ≠ z*y) (hyx : y ≠ z*x)
    (h : chordDet a (z*a) b (z*b) x y = 0) :
    a+b = 0 ∨ x+y = 0 := by
  by_contra! hh
  have hza : (z*a)^n = 1 := by rw [mul_pow,hz,ha,mul_one]
  have hzb : (z*b)^n = 1 := by rw [mul_pow,hz,hb,mul_one]
  have h3 := chordDet_pow hn hc ha hza hb hzb hx hy h
  rw [mul_pow,mul_pow] at h3
  have he3 : b^3 ≠ a^3 := fun e => he (unit_cube_inj hc hb ha e)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hf) (sub_ne_zero.mpr hg))
    (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hyx))
    (product_test (Gon.nonzero hn hz) hh.1 hh.2 (equation he h) (equation he3 h3))

end RankCompetition.NR01.Odd.Cubic
