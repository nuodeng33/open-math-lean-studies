import FirstPoleTransform

/-! In the reciprocal chart the two unknown scalar multiples can be
eliminated before reduction. This treats arbitrarily large values of
the second multiple without assuming a fixed rate of growth. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 19000

namespace CubicRow
variable {K : Type} [Field K] {A : ValuationSubring K} {x a b : K}
    {r v w : CubicRow K}

theorem high_plane (h : r.equation x a b) (j : v.equation x a b) (k : w.equation x a b)
    (f : r.Integral A) (g : v.Integral A) (l : w.Integral A)
    (hd : r.d=1) (hx : 1 < A.valuation x) :
    (red A v.e-red A v.d*red A r.e)*(red A w.z-red A w.d*red A r.z) =
    (red A w.e-red A w.d*red A r.e)*(red A v.z-red A v.d*red A r.z) := by
  have hn : x≠0 := A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hx))
  have hi : A.valuation x⁻¹<1 := by
    apply tiny_factor zero_lt_one hx
    rw [mul_inv_cancel₀ hn,map_one]
  have h' := h.flip hn
  have j' := j.flip hn
  have k' := k.flip hn
  by_cases hb : A.valuation (b/x^3)≤1
  · have ha := h'.bound f.reverse hd hi.le hb
    have r0 := h'.small f.reverse hi ha hb
    have v0 := j'.small g.reverse hi ha hb
    have w0 := k'.small l.reverse hi ha hb
    dsimp only [reverse] at r0 v0 w0
    rw [hd,red_one,mul_one] at r0
    linear_combination (red A w.z-red A w.d*red A r.z)*(v0-red A v.d*r0) -
      (red A v.z-red A v.d*red A r.z)*(w0-red A w.d*r0)
  have hv := h'.steep j' f.reverse g.reverse hd hi.le (lt_of_not_ge hb)
  have hw := h'.steep k' f.reverse l.reverse hd hi.le (lt_of_not_ge hb)
  dsimp only [reverse] at hv hw
  rw [hv,hw,sub_self,sub_self,mul_zero,mul_zero]
end CubicRow

namespace Profile
variable {K : Type} [Field K] {A : ValuationSubring K} [CharZero (ResidueField A)]
    {x s b : K} {r v w : CubicRow K} (p : Profile (ResidueField A))

structure Matches (r v w : CubicRow K) : Prop where
  q6 : red A r.q=p.q6
  q5 : red A v.q=p.q5
  q3 : red A w.q=p.q3
  z6 : red A r.z=p.z6
  z5 : red A v.z=p.z5
  z3 : red A w.z=p.z3
  d6 : r.d=1
  d5 : red A v.d=0
  d3 : red A w.d=p.core 4
  e6 : red A r.e=p.core 5-2*p.core 7
  e5 : red A v.e=p.core 4
  e3 : red A w.e=2*(p.core 5-p.core 7)*p.core 4-p.chi

theorem cubic_cases (t : p.triangle)
    (h : r.equation x (x*s) b) (j : v.equation x (x*s) b) (k : w.equation x (x*s) b)
    (f : r.Integral A) (g : v.Integral A) (l : w.Integral A)
    (m : p.Matches r v w) (hs : 1 < A.valuation s)
    (low : A.valuation x≤1 →
      p.e=red A x*(p.chi-p.core 4*p.core 7) ∧ p.p7=p.core 3*p.e-red A x*p.e)
    (high : 1 < A.valuation x →
      p.core 4≠0 ∧ p.chi=p.core 4*p.core 7 ∧ p.e=0) :
    p.finalThree := by
  rcases le_or_gt (A.valuation x) 1 with hx|hx
  · obtain ⟨e,p7⟩ := low hx
    rcases le_or_gt (A.valuation b) 1 with hb|hb
    · have ha := h.bound f m.d6 hx hb
      have tiny := tiny_factor zero_lt_one hs (by rw [mul_comm];exact ha : A.valuation (s*x)≤1)
      have rz := (red_vanish hx).mpr tiny
      rw [rz,zero_mul] at e
      rw [e,mul_zero,mul_zero,sub_self] at p7
      have r0 := h.small f tiny ha hb
      have v0 := j.small g tiny ha hb
      have w0 := k.small l tiny ha hb
      rw [m.q6,m.z6,m.d6,red_one,mul_one] at r0
      rw [m.q5,m.z5,m.d5,mul_zero,sub_zero] at v0
      rw [m.q3,m.z3,m.d3] at w0
      exact p.regular t (red A (x*s)) (red A b) e p7 r0 v0 w0
    have u := h.steep j f g m.d6 hx hb
    have y := h.steep k f l m.d6 hx hb
    rw [m.z5,m.d5,zero_mul] at u
    rw [m.z3,m.z6,m.d3] at y
    exact p.line (red A x) e p7 u y
  obtain ⟨bb,chi,e⟩ := high hx
  have z := CubicRow.high_plane h j k f g l m.d6 hx
  rw [m.e5,m.e6,m.e3,m.d5,m.d3,m.z3,m.z6,m.z5] at z
  apply p.plane bb chi e
  linear_combination z

#print axioms CubicRow.high_plane
#print axioms cubic_cases
end Profile
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
