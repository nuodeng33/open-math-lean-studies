import FirstPeakOcticPairedWallFlip
import FirstPeakOcticPairedReciprocalScale
import Mathlib.RingTheory.Valuation.Basic

/-! The simultaneous poles of the half-difference and constant lead to a projective face with no direction. Only rows 1,2,4,5,6,7,8,9 are required. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

def target (p : Point K) := 20*p.b^3*p.P+p.b*p.Q+20*p.a^3*p.L
def difference (q : Point K) (z J : K) (i : Fin 11) :=
  flux (atC q 1) z J 0 1 i-flux (atC q 0) z J 0 1 i

structure Cross (q : Point K) (k v : K) : Prop where
  live : k≠0 ∨ v≠0
  m : H q.a q.b q.n=0
  a : -8*q.a*v+q.f*k=0
  b : -8*q.b*v+q.g*k=0
  e : target q=0
  s : q.s=0
  r : q.r=0
  f : q.f*q.g=0
  l : 40*q.a-2*q.f*(q.t+1)+60*q.b^2*q.P-q.g^2*q.P/3+q.Q=0
  h : 40*q.b-2*q.g*(q.t+1)+60*q.a^2*q.L-q.f^2*q.L/3=0

variable {q : Point K} {k v : K}

theorem cross (live : k≠0 ∨ v≠0) (m : 120*q.a*q.b+q.n=0)
    (a : flux q 0 (-6*target q) k v 1=0) (b : flux q 0 (-6*target q) k v 2=0)
    (d : ∀ i : Fin 11, 4≤ i.val → difference q 0 (-6*target q) i=0) :
    Cross q k v := by
  have h4 := d 4 (by decide)
  have h5 := d 5 (by decide)
  have h6 := d 6 (by decide)
  have h7 := d 7 (by decide)
  have h8 := d 8 (by decide)
  have h9 := d 9 (by decide)
  simp [flux,difference,atC,f1,f2,f4,f5,f6,f7,f8,f9] at a b h4 h5 h6 h7 h8 h9
  have s : q.s=0 := h5
  have r : q.r=0 := h6
  have e : target q=0 := h4
  refine ⟨live,m,?_,?_,e,s,r,?_,?_,?_⟩
  · linear_combination a/54
  · linear_combination b/54
  · unfold target at h7 e
    linear_combination -h7/36-3*e-6*q.a*r-6*q.b*s
  · linear_combination h8/54+4*s+4*q.P*q.b*r
  linear_combination h9/54+4*r+4*q.L*q.a*s

theorem Cross.impossible (h : Cross q k v) (l : q.L=0)
    (d : Axes q.a q.f q.s q.b q.g q.r q.n q.P q.Q) : False := by
  have t := h.h
  rw [l] at t
  have g : q.g≠0 := by
    intro z
    rw [z] at t
    have y : q.b=0 := by linear_combination t/40
    have z' := d.odd
    simp [y,z,h.r] at z'
  have v0 : v≠0 := by
    intro z
    have b := h.b
    rw [z,mul_zero,zero_add] at b
    exact mul_ne_zero g (h.live.resolve_right (not_not.mpr z)) b
  have f := (mul_eq_zero.mp h.f).resolve_right g
  have a := h.a
  rw [f] at a
  have az : q.a=0 := by apply mul_right_cancel₀ v0;linear_combination -a/8
  have n : q.n=0 := by simpa [H,az] using h.m
  have s := h.e
  rw [target,l] at s
  obtain ⟨p,w⟩ : q.P=0 ∧ q.Q=0 := by
    by_cases z : q.b=0
    · have u := h.l
      rw [az,f,z] at u
      rcases mul_eq_zero.mp d.separated with p|w
      · rw [p] at u
        exact ⟨p,by linear_combination u⟩
      rw [w] at u
      refine ⟨?_,w⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 g)
      linear_combination -3*u
    apply columns z d.separated
    unfold T
    linear_combination s
  have q0 := d.other
  simp [az,f,h.s,n,p,w] at q0

theorem Cross.reverse (h : Cross q k v) (p : q.P=0) (w : q.Q=0) :
    Cross (mirror q) k v := by
  refine ⟨h.live,?_,h.b,h.a,?_,h.r,h.s,?_,?_,?_⟩
  · simp only [mirror,H]
    have e := h.m
    unfold H at e
    linear_combination e
  · have e := h.e
    rw [target,p,w] at e
    simp only [target,mirror]
    linear_combination e
  · exact (mul_comm _ _).trans h.f
  · simp only [mirror]
    linear_combination h.h
  have e := h.l
  rw [p,w] at e
  simp only [mirror]
  linear_combination e

#print axioms cross
#print axioms Cross.impossible
#print axioms Cross.reverse
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! A single normalization works at every integral sample of both constants. Only the first four rows see u, and only the lower seven see c. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

variable {q : Point K}

omit [CharZero K] in
theorem raw_scale (q : Point K) {a b : K} (an : a≠0) (bn : b≠0) (i : Fin 11) :
    raw q i=factor a b i*raw (normalized q a b) i := by
  fin_cases i
  · exact restore0 q an bn
  · exact restore1 q an bn
  · exact restore2 q an bn
  · exact restore3 q an bn
  · exact restore4 q an bn
  · exact restore5 q an bn
  · exact restore6 q an bn
  · exact restore7 q an bn
  · exact restore8 q an bn
  · exact restore9 q an bn
  · exact restore10 q an bn

theorem raw_integral {R : Type} [CommRing R] (φ : R →+* K) (p : Point R) (i : Fin 11) :
    ∃ k, φ k=54*raw (move φ p) i := by
  fin_cases i
  · exact ⟨_,link0 φ p⟩
  · exact ⟨_,link1 φ p⟩
  · exact ⟨_,link2 φ p⟩
  · exact ⟨_,link3 φ p⟩
  · exact ⟨_,link4 φ p⟩
  · exact ⟨_,link5 φ p⟩
  · exact ⟨_,link6 φ p⟩
  · exact ⟨_,link7 φ p⟩
  · exact ⟨_,link8 φ p⟩
  · exact ⟨_,link9 φ p⟩
  · exact ⟨_,link10 φ p⟩

omit [CharZero K] in
theorem high_free (q : Point K) (c : K) (i : Fin 11) (h : i.val<4) :
    raw (atC q c) i=raw q i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · norm_num [raw,h0,atC]
  · norm_num [raw,h1,atC]
  · norm_num [raw,h2,atC]
  · norm_num [raw,h3,atC]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

omit [CharZero K] in
theorem criterion {p e x b : K} (s : v p<1) (h : v x≤1)
    (u : v (e-x)<1) (w : v ((1-p)*e-b)<1) :
    v (b-x)<1 := by
  have l := v.map_sub_lt (v.map_sub_lt u w)
    (show v (p*e)<1 by
      have k := v.map_add_le u.le h
      rw [sub_add_cancel] at k
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le k).trans_lt s)
  rw [show e-x-((1-p)*e-b)-p*e=b-x by ring] at l
  exact l

#print axioms raw_scale
#print axioms raw_integral
#print axioms high_free
#print axioms criterion
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
