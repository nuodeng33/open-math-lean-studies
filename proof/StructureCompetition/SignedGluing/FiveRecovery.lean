module

public import StructureCompetition.SignedGluing.FiveHistory

/-!
# Recovering all eight original prefix coordinates

FIVE-JOINT.md §1 and PAIR-OBSTRUCTION.md (7a). Use seven rows
of the leading readout and three rows of the octic. The only variable
denominator in the inverse is h.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def solveTen (x y z w p q r u v a : ℝ) : BasisData :=
  let s := x/2
  let t := y/2
  let k := (z-2*s*t)/2
  let j := w-s^2
  let b := (p-t^2-j*(s+u))/2
  let c := (q-2*s*k-j*(t+v))/2
  let d := (r-2*s*c-2*t*b-j*(k+a+s*v+t*u))/2
  ⟨s,t,k,0,u,v,a,b,c,d⟩

def solveTable (f g : ℝ[X]) :=
  solveTen (f.coeff 22) (f.coeff 21) (f.coeff 19) (f.coeff 20)
    (f.coeff 18) (f.coeff 17) (f.coeff 15) (g.coeff 6) (g.coeff 5) (g.coeff 3)

def solvePrefix (f g : ℝ[X]) := (solveTable f g).representative

theorem solve_code (D : BasisData) :
    solveTen D.encode.f22 D.encode.f21 D.encode.f19 D.encode.f20
      D.encode.f18 D.encode.f17 D.encode.f15 D.u D.v D.w =
      basisRows D.octic D.twelve 0 := by
  simp only [solveTen,BasisData.encode,basisRows,BasisData.octic,BasisData.twelve,
    coeff_C_mul,coeff_X_pow,coeff_add]
  norm_num
  repeat' first | constructor | ring

variable {P : Prefix} {f g : ℝ[X]}

theorem WeakPoint.table (h : WeakPoint P f g) : solveTable f g = P.table := by
  let d := (tenRows f (P.T*P.H)).decode
  have he : basisRows d.octic d.twelve 0 = P.table :=
    recoveredTable_eq h.standard h.square (mul_mem_mul (T_mem P) (U_le_V P (H_mem P)))
  obtain ⟨h₆,h₅,h₃⟩ := octic_rows h.old
  have hd : d.u = P.h6 ∧ d.v = P.h5 ∧ d.w = P.h3 := by
    have hu := congrArg BasisData.u he
    have hv := congrArg BasisData.v he
    have hw := congrArg BasisData.w he
    simpa [basisRows,BasisData.octic,Prefix.table,coeff_C_mul,coeff_X_pow] using And.intro hu (And.intro hv hw)
  have hh := solve_code d
  have ht : d.encode = tenRows f (P.T*P.H) := TenRows.encode_decode _
  rw [ht,hd.1,hd.2.1,hd.2.2,he] at hh
  rw [solveTable,h₆,h₅,h₃]
  exact hh

theorem WeakPoint.recovered (h : WeakPoint P f g) (hh : P.h ≠ 0) : solvePrefix f g = P := by
  rw [solvePrefix,h.table,Prefix.table_inverse hh]

end
end StructureCompetition.SignedGluing
