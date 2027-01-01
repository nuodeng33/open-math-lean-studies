import GermGraph

namespace Germ

structure Cubic (R : Type*) where
  a : R
  b : R
  c : R

namespace Cubic
variable {R : Type*} [CommRing R]

def mul (d v : Cubic R) : Cubic R :=
  ⟨d.a+v.a,d.b+d.a*v.a+v.b,d.c+d.b*v.a+d.a*v.b+v.c⟩

def scale (t : R) (v : Cubic R) : Cubic R :=
  ⟨t*v.a,t^2*v.b,t^3*v.c⟩

def logTerm (v : Cubic R) : Bool → R
  | false => 2*v.b-v.a^2
  | true => 3*v.c-3*v.a*v.b+v.a^3

theorem additive (d v : Cubic R) (t : R) (i : Bool) :
    (d.mul (v.scale t)).logTerm i = d.logTerm i + t^exponent i * v.logTerm i := by
  cases i <;> simp only [mul,scale,logTerm,exponent] <;> ring

open PowerSeries
variable {K : Type*} [Field K]

noncomputable def lift (d : Cubic K) : Cubic K⟦X⟧ := ⟨C d.a,C d.b,C d.c⟩

theorem log_lift (d : Cubic K) (i : Bool) :
    d.lift.logTerm i = PowerSeries.C (d.logTerm i) := by
  cases i <;> simp [logTerm,lift,map_ofNat]

end Cubic

open PowerSeries
namespace Chart
variable {K : Type*} [Field K] [CharZero K]
variable (A B : Chart K) (x y : K⟦X⟧) (b c : ℕ)

structure Terms where
  left : Cubic K⟦X⟧
  right : Cubic K⟦X⟧
  d : Cubic K
  e : left = d.lift.mul (right.scale (C ((b:K)/c)))
  l : ∀ i, left.logTerm i = (exponent i : K⟦X⟧) * ((A.series i).subst x : K⟦X⟧)
  r : ∀ i, right.logTerm i = (exponent i : K⟦X⟧) * ((B.series i).subst y : K⟦X⟧)
  xb : constantCoeff x = 0
  yc : constantCoeff y = 0
  xo : x.order = b
  yo : y.order = c
  bp : b ≠ 0
  cp : c ≠ 0

namespace Terms
variable {A B x y b c} (T : A.Terms B x y b c)
include T

theorem comparison (i : Bool) :
    (exponent i : K⟦X⟧) * ((A.series i).subst x : K⟦X⟧) =
    C (T.d.logTerm i) +
      C (((b:K)/c)^exponent i) *
      ((exponent i : K⟦X⟧) * ((B.series i).subst y : K⟦X⟧)) := by
  rw [← T.l,T.e,Cubic.additive,Cubic.log_lift,T.r,map_pow]

theorem disappears (i : Bool) : T.d.logTerm i = 0 := by
  have he := congrArg PowerSeries.constantCoeff (T.comparison i)
  have e₁ : constantCoeff ((A.series i).subst x : K⟦X⟧) = 0 :=
    constantCoeff_subst_eq_zero T.xb _ (A.at_zero i)
  have e₂ : constantCoeff ((B.series i).subst y : K⟦X⟧) = 0 :=
    constantCoeff_subst_eq_zero T.yc _ (B.at_zero i)
  simp only [map_mul,map_add,constantCoeff_C,e₁,e₂,mul_zero,add_zero] at he
  exact he.symm

theorem toPull : A.Pull B x y b c := by
  refine ⟨T.xb,T.yc,T.xo,T.yo,T.bp,T.cp,?_⟩
  intro i
  have he := T.comparison i
  rw [T.disappears i,map_zero,zero_add,mul_left_comm] at he
  have hu : IsUnit (exponent i : K⟦X⟧) := by
    have hk : IsUnit (exponent i : K) :=
      IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (by cases i <;> decide))
    simpa only [map_natCast] using hk.map (PowerSeries.C (R:=K))
  exact hu.mul_left_cancel he

end Terms
end Chart
end Germ
