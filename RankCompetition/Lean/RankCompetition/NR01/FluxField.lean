module

public import Mathlib.Basic.Real.Basic

/-!
A degree-four flux. The derivative formulas are checked separately. The
last two terms are divergences after multiplication by the common density.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.NR01.Flux

def f1 (u v : ℝ) : ℝ :=
  (-418*u + 27*u*v + 76*u*v^2 - 272*u*v^3 + 459*u^3 - 421*u^3*v) / 750

def f1u (u v : ℝ) : ℝ :=
  (-418 + 27*v + 76*v^2 - 272*v^3 + 1377*u^2 - 1263*u^2*v) / 750

def f1v (u v : ℝ) : ℝ :=
  (27*u + 152*u*v - 816*u*v^2 - 421*u^3) / 750

def f2 (u v : ℝ) : ℝ :=
  (22 - 44*v^2 + 22*v^4 + 1030*u^2 - 22*u^2*v - 491*u^2*v^2 - 210*u^4) / 750

def f2u (u v : ℝ) : ℝ :=
  (2060*u - 44*u*v - 982*u*v^2 - 840*u^3) / 750

def f2v (u v : ℝ) : ℝ :=
  (-88*v + 88*v^3 - 22*u^2 - 982*u^2*v) / 750

def g1 (u v : ℝ) : ℝ :=
  (140 - 103*v - 568*v^2 - 142*v^3 + 86*v^4 - 157*u^2 - 366*u^2*v + 697*u^2*v^2 + 1065*u^4) / 750

def g1u (u v : ℝ) : ℝ :=
  (-314*u - 732*u*v + 1394*u*v^2 + 4260*u^3) / 750

def g1v (u v : ℝ) : ℝ :=
  (-103 - 1136*v - 426*v^2 + 344*v^3 - 366*u^2 + 1394*u^2*v) / 750

def g2 (u v : ℝ) : ℝ :=
  (1339*u + 275*u*v - 1771*u*v^2 - 768*u*v^3 - 727*u^3 - 69*u^3*v) / 750

def g2u (u v : ℝ) : ℝ :=
  (1339 + 275*v - 1771*v^2 - 768*v^3 - 2181*u^2 - 207*u^2*v) / 750

def g2v (u v : ℝ) : ℝ :=
  (275*u - 3542*u*v - 2304*u*v^2 - 69*u^3) / 750

def lam (u v : ℝ) : ℝ :=
  (1555 + 1430*v - 1340*v^2 - 750*v^3 + 465*v^4 - 2032*u^2 - 933*u^2*v + 1101*u^2*v^2 + 664*u^4) / 750

def nu (u v : ℝ) : ℝ :=
  (-8609 + 568*v + 10272*v^2 - 568*v^3 - 1663*v^4 + 8470*u^2 + 891*u^2*v - 2325*u^2*v^2 + 562*u^4) / 750

def d (u v : ℝ) := u^2+v^2-1
def radius (u v : ℝ) := (5/6:ℝ)*(2-v-u^2-v^2)
def a0 (u v : ℝ) := v-1+(2/3:ℝ)*u^2+radius u v
def b0 (u v : ℝ) := u*(1+2*v)/3

def ef (u v r₁ r₂ α β : ℝ) :=
  2*(r₁*f1 u v+r₂*f2 u v)+f1u u v*α+f1v u v*(β-u)+f2u u v*β-f2v u v*(d u v+α)

def jg (u v r₁ r₂ α β : ℝ) :=
  (g2u u v-g1v u v)*(α*(-d u v-α)-β*(β-u))+
    2*r₁*(g1 u v*β+g2 u v*(-d u v-α))-
    (1+2*r₂)*(g1 u v*α+g2 u v*(β-u))

end RankCompetition.NR01.Flux
