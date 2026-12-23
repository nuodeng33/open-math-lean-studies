module

public import StructureCompetition.PencilSelection.OneDirection

/-!
# Reading sextic coefficients in the quartic frame

PENCIL-44.md §1 and ONE-DIRECTION.md §2. Decompose the two short
polynomials using L times X² and X before eliminating the residual
cubic. The only nonconstant denominator will be the octic residual.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure Sextic where
  c6 : ℝ
  c5 : ℝ
  c4 : ℝ
  c3 : ℝ
  c2 : ℝ
  c1 : ℝ
  c0 : ℝ

def Sextic.poly (a : Sextic) : ℝ[X] :=
  C a.c6*X^6 + C a.c5*X^5 + C a.c4*X^4 + C a.c3*X^3 + C a.c2*X^2 + C a.c1*X+C a.c0

def seedShort (x : SeedVector) (j : ℕ) : Sextic :=
  ⟨slot j x,slot (j+1) x,slot (j+2) x,slot (j+3) x,slot (j+4) x,
    slot (j+5) x,slot (j+6) x⟩

def Sextic.four (a : Sextic) (P : Prefix) := a.c4-a.c6*P.d
def Sextic.three (a : Sextic) (P : Prefix) := a.c3-a.c6*P.e-a.c5*P.d
def Sextic.two (a : Sextic) (P : Prefix) := a.c2-a.c5*P.e-a.four P*P.d
def Sextic.one (a : Sextic) (P : Prefix) := a.c1-a.four P*P.e

def Sextic.old (a : Sextic) (P : Prefix) :=
  C (a.four P)*P.L+C (a.two P)*X^2+C (a.one P)*X+C a.c0

def Prefix.dropL (P : Prefix) := P.d^2+P.u*P.d-P.h4
def Prefix.drop2 (P : Prefix) := P.e^2+P.v*P.e-P.h2-P.dropL*P.d
def Prefix.drop1 (P : Prefix) := -P.h1-P.dropL*P.e

theorem seedShort_poly (x : SeedVector) (j : ℕ) : (seedShort x j).poly = seedLow j x := rfl

theorem Sextic.expand (a : Sextic) (P : Prefix) :
    a.poly = P.low a.c6 a.c5 (a.three P)+a.old P := by
  simp only [Sextic.poly,Prefix.low,Sextic.old,Sextic.four,Sextic.three,Sextic.two,Sextic.one,
    Prefix.L,quartic,map_sub,map_mul]
  ring

theorem Sextic.old_mem (a : Sextic) (P : Prefix) : a.old P ∈ P.V :=
  early_le_V P (early.add_mem (early.add_mem (early.add_mem
    (mul_C_mem _ (L_mem P)) (mul_C_mem _ early_X2)) (mul_C_mem _ early_X))
    (constant_in early_one _))

theorem Prefix.drop_identity (P : Prefix) :
    P.L^2-P.H = C P.dropL*P.L+C P.drop2*X^2+C P.drop1*X-P.low P.u P.v P.h := by
  simp only [Prefix.dropL,Prefix.drop2,Prefix.drop1,Prefix.h,Prefix.u,Prefix.v,
    Prefix.L,quartic,Prefix.H,Prefix.low,map_sub,map_neg,map_add,map_pow,map_mul,map_ofNat]
  ring

end
end StructureCompetition.PencilSelection
