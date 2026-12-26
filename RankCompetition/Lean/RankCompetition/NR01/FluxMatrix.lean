module

public import RankCompetition.NR01.FluxField

/-!
The two-by-two blocks and the last Schur complement after subtracting
the disk constraint and introducing the unit circle multiplier.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.NR01.Flux

def curl (u v : ℝ) := g1v u v - g2u u v
def a (u v : ℝ) := (f1u u v-f2v u v + curl u v*d u v - g1 u v)/2 - lam u v*a0 u v
def b (u v : ℝ) := (f2u u v+f1v u v - curl u v*u - g2 u v)/2 - lam u v*b0 u v
def c (u v : ℝ) := f1 u v - d u v*g2 u v - u*nu u v
def e (u v : ℝ) := f2 u v + u*g2 u v - v*nu u v
def zz (u v : ℝ) :=
  -u*f1v u v - d u v*f2v u v + u*g2 u v - u^2 + nu u v*d u v +
    lam u v*(a0 u v^2+b0 u v^2-radius u v^2)
def h (u v : ℝ) := curl u v + lam u v
def g (u v : ℝ) := 18 + nu u v
def det (u v : ℝ) := h u v * g u v - g1 u v^2 - g2 u v^2

def schur (u v : ℝ) :=
  det u v * zz u v - g u v * (a u v^2+b u v^2) - h u v * (c u v^2+e u v^2) +
    2*(a u v*(-g2 u v*c u v-g1 u v*e u v) + b u v*(g1 u v*c u v-g2 u v*e u v))

end RankCompetition.NR01.Flux
