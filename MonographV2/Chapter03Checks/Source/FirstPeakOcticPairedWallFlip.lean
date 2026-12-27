import FirstPeakOcticPairedIntegral
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import FirstPeakOcticVerticalCenter
import Mathlib.Tactic.Ring

/-! At a pole of the final displacement, the top four equations are unchanged. The last seven are replaced by their exact coefficients of c. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

variable {R : Type} [CommRing R]

def slope4 (q : Point R) :=
    -18*q.n*q.x-2160*q.a*q.b*q.x

def slope5 (q : Point R) :=
    108*q.s

def slope6 (q : Point R) :=
    108*q.r

def slope7 (q : Point R) :=
    54*q.n+108*q.Q*q.b+6480*q.a*q.b-216*q.a*q.r
    -216*q.b*q.s-36*q.f*q.g+36*q.n*q.x+4320*q.a*q.b*q.x
    +2160*q.L*q.a^3+2160*q.P*q.b^3

def slope8 (q : Point R) :=
    54*q.Q+2160*q.a-108*q.f-216*q.s
    -108*q.f*q.t+3240*q.P*q.b^2-216*q.P*q.b*q.r-18*q.P*q.g^2

def slope9 (q : Point R) :=
    2160*q.b-108*q.g-216*q.r-108*q.g*q.t
    +3240*q.L*q.a^2-216*q.L*q.a*q.s-18*q.L*q.f^2

def slope10 (q : Point R) :=
    -90*q.n-486*q.Q*q.b+36*q.Q*q.g+36*q.Q*q.r
    +108*q.Z*q.r-32400*q.a*q.b+1836*q.a*q.g+1080*q.a*q.r
    +1836*q.b*q.f+1080*q.b*q.s-108*q.f*q.g-72*q.f*q.r
    -72*q.g*q.s+108*q.n*q.t-54*q.n*q.x+108*q.Q*q.b*q.t
    +12960*q.a*q.b*q.t-6480*q.a*q.b*q.x-324*q.a*q.g*q.t-324*q.b*q.f*q.t
    +36*q.n*q.t*q.x-20520*q.L*q.a^3+2160*q.L*q.a^2*q.f+540*q.L*q.a^2*q.s
    -54*q.L*q.a*q.f^2-20520*q.P*q.b^3+2160*q.P*q.b^2*q.g+540*q.P*q.b^2*q.r
    -54*q.P*q.b*q.g^2+4320*q.a*q.b*q.t*q.x+2160*q.L*q.a^3*q.t+2160*q.P*q.b^3*q.t

def wall (q : Point R) : Fin 11 → R :=
  ![rep0 q,rep1 q,rep2 q,rep3 q,slope4 q,slope5 q,slope6 q,slope7 q,slope8 q,slope9 q,slope10 q]

def atC (q : Point R) (c : R) := {q with c:=c}
def atU (q : Point R) (u v : R) := {q with u:=u,v:=v}

theorem wall_map (φ : R →+* K) (q : Point R) (i : Fin 11) :
    φ (wall q i)=wall (move φ q) i := by
  fin_cases i <;> simp [map_ofNat,wall,rep0,rep1,rep2,rep3,slope4,slope5,slope6,slope7,slope8,slope9,slope10,move]

def raw (q : Point K) : Fin 11 → K :=
  ![h0 q,h1 q,h2 q,h3 q,h4 q,h5 q,h6 q,h7 q,h8 q,h9 q,h10 q]

theorem wall_high [CharZero K] (q : Point K) (i : Fin 11) (h : i.val<4) :
    wall q i=54*raw q i := by
  fin_cases i
  · norm_num [wall,raw,h0,rep0]
    ring
  · norm_num [wall,raw,h1,rep1]
    ring
  · norm_num [wall,raw,h2,rep2]
    ring
  · norm_num [wall,raw,h3,rep3]
    ring
  all_goals norm_num at h

theorem wall_low [CharZero K] (q : Point K) (i : Fin 11) (h : 4≤ i.val) :
    wall q i=54*(raw (atC q 1) i-raw (atC q 0) i) := by
  fin_cases i
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num [wall,raw,h4,slope4,atC]
    ring
  · norm_num [wall,raw,h5,slope5,atC]
    ring
  · norm_num [wall,raw,h6,slope6,atC]
    ring
  · norm_num [wall,raw,h7,slope7,atC]
    ring
  · norm_num [wall,raw,h8,slope8,atC]
    ring
  · norm_num [wall,raw,h9,slope9,atC]
    ring
  · norm_num [wall,raw,h10,slope10,atC]
    ring

theorem wall_unused (q : Point K) (u v : K) (i : Fin 11) (h : 4≤ i.val) :
    wall (atU q u v) i=wall q i := by
  fin_cases i <;> first | rfl | norm_num at h

theorem raw_unused (q : Point K) (u v : K) (i : Fin 11) (h : 4≤ i.val) :
    raw (atU q u v) i=raw q i := by
  fin_cases i <;> first | rfl | norm_num at h

theorem raw_zero (q : Point K) (u v : K) :
    raw (atU q u v) 0=raw q 0 := rfl

theorem raw_interp (q : Point K) (j : K) (i : Fin 11) (h : i=1 ∨ i=2 ∨ i=3) :
    raw (atU q 1 j) i=raw (atU q 1 1) i+(j-1)*raw (atU q 0 1) i := by
  rcases h with rfl|rfl|rfl <;> simp [raw,atU,h1,h2,h3] <;> ring

#print axioms wall_map
#print axioms wall_high
#print axioms wall_low
#print axioms wall_unused
#print axioms raw_unused
#print axioms raw_zero
#print axioms raw_interp
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired

/-! Homogeneous vertical system. The scaling of P is quadratic in the odd direction. The quotient pair can be normalized once g is nonzero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

structure Face (q : Point K) : Prop where
  live : q.v≠0 ∨ q.u≠0
  directions : Axes q.a q.f q.s q.b q.g q.r q.n q.P q.Q
  base : -H q.a q.b q.n*(q.x^2+6*q.x+6)/6+2*q.f*q.g/3-(q.x+2)*T q.b q.P q.Q=0
  odd : (-40*q.b+2*q.g-60*q.b*q.x+5*q.g*q.x-40*q.b*q.x^2+
    5*q.g*q.x^2/3-8*q.b*q.x^3)*q.v+q.g*q.u=0
  xH : q.x*H q.a q.b q.n=0
  s : q.s=0
  r : q.r=0
  seven : 2*q.x*H q.a q.b q.n/3+H q.a q.b q.n-2*q.f*q.g/3+2*T q.b q.P q.Q=0
  eight : 40*q.a-2*q.f*q.t-2*q.f+60*q.b^2*q.P-q.g^2*q.P/3+q.Q=0
  nine : 20*q.b=(q.t+1)*q.g
  ten : 80*q.a*q.b*q.x*q.t-120*q.a*q.b*q.x+240*q.a*q.b*q.t-600*q.a*q.b-
      6*q.a*q.g*q.t+34*q.a*q.g-6*q.b*q.f*q.t+34*q.b*q.f-2*q.f*q.g+
      2*q.x*q.t*q.n/3-q.x*q.n+2*q.t*q.n-5*q.n/3+
      (40*q.b^3*q.t-380*q.b^3+40*q.b^2*q.g-q.b*q.g^2)*q.P+
      (2*q.b*q.t-9*q.b+2*q.g/3)*q.Q=0

variable {q : Point K}
theorem Face.units (h : Face q) : q.g≠0 ∧ q.v≠0 := by
  have g : q.g≠0 := by
    intro z
    have b : q.b=0 := by
      have t := h.nine
      rw [z,mul_zero] at t
      linear_combination t/20
    have e := h.directions.odd
    simp [b,z,h.r] at e
  refine ⟨g,?_⟩
  intro e
  have y := h.odd
  rw [e,mul_zero,zero_add] at y
  exact mul_ne_zero g (h.live.resolve_left (not_not.mpr e)) y

theorem Face.center (h : Face q) : q.x=0 ∧ q.u=2*q.t*q.v := by
  obtain ⟨g,v⟩ := h.units
  have e : q.a≠0 ∨ q.f≠0 ∨ q.n/q.g≠0 ∨ q.g^2*q.P≠0 ∨ q.Q≠0 := by
    rcases h.directions.other with a|f|s|n|p|t
    · exact .inl a
    · exact .inr (.inl f)
    · exact False.elim (s h.s)
    · exact .inr (.inr (.inl (div_ne_zero n g)))
    · exact .inr (.inr (.inr (.inl (mul_ne_zero (pow_ne_zero 2 g) p))))
    exact .inr (.inr (.inr (.inr t)))
  have k : q.x=0 ∧ q.u/q.v=2*q.t := by
    apply Vertical.center (a:=q.a) (b:=q.b/q.g) (f:=q.f) (n:=q.n/q.g)
      (P:=q.g^2*q.P) (Q:=q.Q) _ _ _ _ _ _ _ _ e
    · rw [←mul_div_assoc,div_eq_iff g]
      exact h.nine
    · have r := h.odd
      apply mul_left_cancel₀ (mul_ne_zero g v)
      rw [mul_zero]
      linear_combination (norm := (field_simp;ring)) r
    · linear_combination (norm := (field_simp;ring)) h.eight
    · have a := h.xH
      unfold H at a ⊢
      apply mul_left_cancel₀ g
      rw [mul_zero]
      linear_combination (norm := (field_simp;ring)) a
    · have a := h.base
      unfold H T at a ⊢
      apply mul_left_cancel₀ g
      rw [mul_zero]
      linear_combination (norm := (field_simp;ring)) a
    · have a := h.seven
      unfold H T at a ⊢
      apply mul_left_cancel₀ g
      rw [mul_zero]
      linear_combination (norm := (field_simp;ring)) a
    · apply mul_left_cancel₀ g
      rw [mul_zero]
      linear_combination (norm := (field_simp;ring)) h.ten
    rw [mul_assoc,h.directions.separated,mul_zero]
  exact ⟨k.1,(div_eq_iff v).mp k.2⟩

#print axioms Face.units
#print axioms Face.center
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! On each of the two active directional charts the c-leading rows force a single center. Both displacement components vanish in the residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

variable {q : Point K}

def mirror (q : Point K) : Point K :=
  {q with a:=q.b,b:=q.a,f:=q.g,g:=q.f,s:=q.r,r:=q.s,P:=q.L,L:=0,Q:=0,Z:=0}

def Closed (q : Point K) : Prop := ∀ i, wall q i=0

theorem displacements (e : Closed q) : q.s=0 ∧ q.r=0 := by
  have a : 108*q.s=0 := e 5
  have b : 108*q.r=0 := e 6
  exact ⟨by linear_combination a/108,by linear_combination b/108⟩

theorem primary (e : Closed q) (v : q.v≠0 ∨ q.u≠0)
    (a : Axes q.a q.f q.s q.b q.g q.r q.n q.P q.Q) (l : q.L=0) : Face q := by
  obtain ⟨s,r⟩ := displacements e
  have e0 : rep0 q=0 := e 0
  unfold rep0 at e0
  have e2 : rep2 q=0 := e 2
  unfold rep2 at e2
  have e4 : slope4 q=0 := e 4
  unfold slope4 at e4
  have e7 : slope7 q=0 := e 7
  unfold slope7 at e7
  have e8 : slope8 q=0 := e 8
  unfold slope8 at e8
  have e9 : slope9 q=0 := e 9
  unfold slope9 at e9
  have e10 : slope10 q=0 := e 10
  unfold slope10 at e10
  rw [l] at e0
  rw [l,r] at e2
  rw [l,s,r] at e7 e10
  rw [s,r] at e8
  rw [l,s,r] at e9
  refine ⟨v,a,?_,?_,?_,s,r,?_,?_,?_,?_⟩
  · unfold H T
    linear_combination e0/54
  · linear_combination e2/54
  · unfold H
    linear_combination -e4/18
  · unfold H T
    linear_combination e7/54
  · linear_combination e8/54
  · linear_combination e9/108
  linear_combination e10/54

omit [CharZero K] in
theorem opposite (e : Closed q) (p : q.P=0) (l : q.Q=0) (d : q.Z=0) :
    Closed (mirror q) := by
  intro i
  fin_cases i
  · have h : rep0 q=0 := e 0
    change rep0 (mirror q)=0
    unfold rep0 at h
    rw [p,l] at h
    simp only [rep0,mirror]
    linear_combination h
  · have h : rep2 q=0 := e 2
    change rep1 (mirror q)=0
    unfold rep2 at h
    simp only [rep1,mirror]
    linear_combination h
  · have h : rep1 q=0 := e 1
    change rep2 (mirror q)=0
    unfold rep1 at h
    rw [p,l] at h
    simp only [rep2,mirror]
    linear_combination h
  · have h : rep3 q=0 := e 3
    change rep3 (mirror q)=0
    unfold rep3 at h
    rw [p,l] at h
    simp only [rep3,mirror]
    linear_combination h
  · have h : slope4 q=0 := e 4
    change slope4 (mirror q)=0
    unfold slope4 at h
    simp only [slope4,mirror]
    linear_combination h
  · have h : slope6 q=0 := e 6
    change slope5 (mirror q)=0
    exact h
  · have h : slope5 q=0 := e 5
    change slope6 (mirror q)=0
    exact h
  · have h : slope7 q=0 := e 7
    change slope7 (mirror q)=0
    unfold slope7 at h
    rw [p,l] at h
    simp only [slope7,mirror]
    linear_combination h
  · have h : slope9 q=0 := e 9
    change slope8 (mirror q)=0
    unfold slope9 at h
    simp only [slope8,mirror]
    linear_combination h
  · have h : slope8 q=0 := e 8
    change slope9 (mirror q)=0
    unfold slope8 at h
    rw [p,l] at h
    simp only [slope9,mirror]
    linear_combination h
  · have h : slope10 q=0 := e 10
    change slope10 (mirror q)=0
    unfold slope10 at h
    rw [p,l,d] at h
    simp only [slope10,mirror]
    linear_combination h

#print axioms displacements
#print axioms primary
#print axioms opposite
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
