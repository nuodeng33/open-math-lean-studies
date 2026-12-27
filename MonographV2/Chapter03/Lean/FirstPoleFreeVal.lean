import FirstPoleWideRowThree
import FirstPoleWideThin
import FirstPoleFreeLinearLimit

/-! Reduction of the first direction in one scale. Choose a generator of the larger of the two principal fractional ideals. The equations are exact identities, including the unscaled remainders. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear

structure Data (K : Type) where
  e : K
  z : K
  v : K
  f : K
  g : K
  B : K
  j : K
  p : K
  h : K
  n : K
  d : K
  R : K
  k : K
  m : K
  i : K
  b : K
  c : K
  a : K
  r : K
  s : K

namespace Data
variable (w : Data K)

structure Equations : Prop where
  j : w.j=w.e*w.n
  p : w.e*w.p=w.z*w.h
  tenth : w.f=w.v*w.d^2+w.z*w.r
  seventh : w.j-w.p=w.R*w.f+w.z*w.s
  sixth : w.B*w.f= -w.z*w.k+w.e*((-10*w.f+80*w.v-2*w.j-w.p)/6+w.z*w.i)+w.e^2*w.m
  fifth : w.z*w.B*w.g=w.e^2*w.d+w.z*w.a
  third : w.B*(w.j-w.p+8*w.f)=w.z*w.b+w.e^2*w.c

variable (A : ValuationSubring K)

structure Limits (L U G : ResidueField A) : Prop where
  nL : L≠0
  nU : U≠0
  ne : w.e≠0
  nz : w.z≠0
  tiny : A.valuation w.e<1
  fast : A.valuation (w.z/w.e)<1
  parity : A.valuation w.v≤A.valuation (w.e^2) →
    A.valuation w.v<A.valuation (w.e^2)
  h : reads A w.h (-4*L/3)
  n : reads A w.n (-2*L)
  d : reads A w.d (-8/3)
  R : reads A w.R (-8/3)
  k : reads A w.k (-L/8)
  m : reads A w.m (-3*L/8-L)
  i : A.valuation w.i≤1
  b : reads A w.b (-7*L/3)
  c : reads A w.c (L/3)
  a : reads A w.a 8
  g : reads A w.g G
  r : reads A w.r (9*G*L/64-U)
  s : reads A w.s (G*L/3-4*U/3)

structure Scale (ρ : K) : Prop where
  nonzero : ρ≠0
  e : A.valuation (w.e/ρ)≤1
  v : A.valuation (w.v/ρ)≤1
  full : red A (w.e/ρ)≠0 ∨ red A (w.v/ρ)≠0

variable {A w}
theorem choose (h : w.e≠0) (A : ValuationSubring K) : ∃ ρ : K, w.Scale A ρ := by
  have u : A.valuation w.e≠0 := A.valuation.ne_zero_iff.mpr h
  have m (x : K) (a : x≠0) : A.valuation (x/x)≤1 ∧ red A (x/x)≠0 := by
    rw [div_self a,map_one,red_one]
    exact ⟨le_rfl,one_ne_zero⟩
  rcases le_total (A.valuation w.e) (A.valuation w.v) with b|b
  · have r := (pos_of_ne_zero u).trans_le b
    have n := A.valuation.ne_zero_iff.mp r.ne'
    refine ⟨w.v,n,?_,(m _ n).1,Or.inr (m _ n).2⟩
    rw [map_div₀]
    exact (div_le_one₀ r).mpr b
  refine ⟨w.e,h,(m _ h).1,?_,Or.inl (m _ h).2⟩
  rw [map_div₀]
  exact (div_le_one₀ (pos_of_ne_zero u)).mpr b

#print axioms choose
end Data
section
variable {A : ValuationSubring K}

variable {P Q : K} {p q : ResidueField A}

theorem drop_factor (v : reads A (P*Q) p) (a : reads A P q) (n : q≠0) :
    A.valuation Q≤1 := by
  have e := v.1
  rwa [map_mul,val_unit a n,one_mul] at e

theorem drop_right (v : reads A (P*Q) p) (a : reads A Q q) (n : q≠0) :
    A.valuation P≤1 := by
  have e := v.1
  rwa [map_mul,val_unit a n,mul_one] at e

theorem div_value (n : Q≠0) (a : reads A P p) (b : reads A Q q) (u : q≠0) :
    reads A (P/Q) (p/q) := by
  have m : A.valuation (P/Q)≤1 := by rw [map_div₀,val_unit b u,div_one];exact a.1
  have e := ((reads.of_le m).mul b).2
  rw [div_mul_cancel₀ _ n,a.2] at e
  exact ⟨m,(eq_div_iff u).mpr e.symm⟩

theorem neg_read (a : reads A P p) : reads A (-P) (-p) := by
  have z : reads A (0:K) 0 := ⟨by rw [map_zero];exact zero_le,red_zero _⟩
  simpa only [zero_sub] using z.sub a

variable [CharZero K] [CharZero (ResidueField A)]

theorem div_nat (a : reads A P p) (n : ℕ) (hn : n≠0) :
    reads A (P/n) (p/n) :=
  div_value (Nat.cast_ne_zero.mpr hn) a (natural n) (Nat.cast_ne_zero.mpr hn)

#print axioms div_value
#print axioms div_nat

end

namespace Data
variable {w : Data K} {A : ValuationSubring K}
variable {L U G : ResidueField A} {ρ : K}
variable (r : w.Equations) (l : w.Limits A L U G) (s : w.Scale A ρ)

def aux (w : Data K) (ρ : K) := w.z/(w.e*ρ)

include l s in
theorem tiny_scale : reads A (w.z/ρ) 0 := by
  have h := (reads.of_lt l.fast).mul (reads.of_le s.e)
  rw [zero_mul,show w.z/w.e*(w.e/ρ)=w.z/ρ by rw [←mul_div_assoc,div_mul_cancel₀ _ l.ne]] at h
  exact h

include r l s in
theorem reduced [CharZero (ResidueField A)] :
    let E := red A (w.e/ρ)
    let v := red A (w.v/ρ)
    let u := red A (w.aux ρ)
    A.valuation (w.aux ρ)≤1 ∧
    reads A (w.f/ρ) (64*v/9) ∧
    reads A (w.p/ρ) (-4*L*u/3) ∧
    reads A (w.j/ρ) (-2*(E*L)) ∧
    -2*(E*L)-(-4*L*u/3)= -8*(64*v/9)/3 := by
  intro E v u
  have z0 := tiny_scale l s
  have f : reads A (w.f/ρ) (64*v/9) := by
    have t := (((reads.of_le s.v).mul l.d).mul l.d).add (z0.mul l.r)
    rw [r.tenth]
    unfold v
    convert t using 1 <;> ring
  have j : reads A (w.j/ρ) (-2*(E*L)) := by
    rw [r.j]
    unfold E
    convert (reads.of_le s.e).mul l.n using 1 <;> ring
  have p : reads A (w.p/ρ) (-2*(E*L)-((-8/3)*(64*v/9))) := by
    have t := j.sub ((l.R.mul f).add (z0.mul l.s))
    rw [zero_mul,add_zero] at t
    convert t using 1
    linear_combination -r.seventh/ρ
  have e : w.aux ρ*w.h=w.p/ρ := by
    unfold aux
    rw [div_mul_eq_mul_div,←r.p,mul_div_mul_left _ _ l.ne]
  have t : A.valuation (w.aux ρ)≤1 := by
    have h0 := p
    rw [←e] at h0
    exact drop_right h0 l.h (div_ne_zero (mul_ne_zero (by norm_num) l.nL) (by norm_num))
  have h : reads A (w.p/ρ) (-4*L*u/3) := by
    rw [←e]
    convert (reads.of_le t).mul l.h using 1
    unfold u
    ring
  refine ⟨t,f,h,j,?_⟩
  have a := p.2.symm.trans h.2
  linear_combination a

#print axioms tiny_scale
#print axioms reduced
end Data
end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
