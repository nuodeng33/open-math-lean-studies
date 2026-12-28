module

public import StructureCompetition.PencilSelection.SexticRows

/-!
# Recovering the lower member of the pencil

ONE-DIRECTION.md §2. Solve for the L² coordinate of the sextic
by its cubic term. Multiplication by H then gives the four terms
coupled to T and the six residual entries modulo the old space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Sextic.ratio (a : Sextic) (P : Prefix) := -(a.three P)/P.h
def Sextic.betaFirst (a : Sextic) (P : Prefix) := a.c6+a.ratio P*P.u
def Sextic.betaSecond (a : Sextic) (P : Prefix) := a.c5+a.ratio P*P.v
def Sextic.offset (a : Sextic) (P : Prefix) := a.four P-a.ratio P*P.dropL

def Sextic.cross (a : Sextic) (P : Prefix) : Quad :=
  ⟨1,a.ratio P,a.betaFirst P,a.betaSecond P⟩

def pencilRows (P : Prefix) (a b : Sextic) (c : ℝ) : Rows :=
  ⟨c-a.ratio P,a.two P-a.ratio P*P.drop2,a.one P-a.ratio P*P.drop1,
    b.c6,b.c5,b.three P⟩

variable {P : Prefix}

theorem Sextic.ratio_eq (a : Sextic) (h : P.h ≠ 0) :
    a.three P = -(a.ratio P*P.h) := by
  rw [Sextic.ratio,div_mul_cancel₀ _ h,neg_neg]

theorem Sextic.split (a : Sextic) (h : P.h ≠ 0) :
    a.poly = C (a.ratio P)*(P.L^2-P.H) + C (a.betaFirst P)*(P.L*X^2) +
      C (a.betaSecond P)*(P.L*X)+C (a.offset P)*P.L+
      C (a.two P-a.ratio P*P.drop2)*X^2+C (a.one P-a.ratio P*P.drop1)*X+C a.c0 := by
  rw [a.expand P,a.ratio_eq h,P.drop_identity]
  simp only [Prefix.low,Sextic.old,Sextic.betaFirst,Sextic.betaSecond,Sextic.offset,
    map_sub,map_neg,map_add,map_mul]
  ring

theorem lower_reading (h : P.h ≠ 0) (a b : Sextic) (c : ℝ) :
    weakLower P c a.poly b.poly -
      (P.T*P.operand (a.cross P)+P.rows (pencilRows P a b c)) ∈ P.V := by
  convert P.V.add_mem (P.V.add_mem (mul_C_mem (a.offset P) (T_mem P))
    (mul_C_mem a.c0 (U_le_V P (H_mem P)))) (b.old_mem P) using 1
  rw [weakLower,a.split h,b.expand P]
  simp only [Prefix.T,Prefix.operand,Prefix.rows,Sextic.cross,pencilRows,
    map_one,map_sub,map_mul]
  ring

end
end StructureCompetition.PencilSelection
