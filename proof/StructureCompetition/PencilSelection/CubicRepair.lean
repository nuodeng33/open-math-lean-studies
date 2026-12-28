module

public import StructureCompetition.PencilSelection.MovingLines

/-!
# A single cubic correction at a root of the first test

ONE-DIRECTION.md §2. The half-coordinate convention gives half the
original separating entry and one quarter of the first cubic. The
single correction agrees with the second cubic divided by 8pΔ.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Entry.separator (E : Entry) (P : Prefix) := wedge E.b P.drops
def Entry.numerator (E : Entry) (P : Prefix) := wedge E.z P.drops

def Entry.cubic (E : Entry) (P : Prefix) :=
  E.p*(E.numerator P)^2 + 2*wedge E.b E.z*E.separator P

def Entry.ratio (E : Entry) (P : Prefix) := E.numerator P/E.separator P

def Entry.correction (E : Entry) (P : Prefix) :=
  (E.w-crossTerm E.b/E.p+P.h/2*E.p*(E.ratio P)^2)/2

def Entry.secondCubic (E : Entry) (P : Prefix) :=
  (E.p*E.w-crossTerm E.b)*E.separator P-P.h*E.p*wedge E.b E.z

variable {E : Entry} {P : Prefix} {F G : ℝ[X]} {t : ℝ}

theorem Entry.separation (E : Entry) (P : Prefix) :
    E.b.1*E.numerator P-E.z.1*E.separator P=-P.u*wedge E.b E.z ∧
    E.b.2*E.numerator P-E.z.2*E.separator P=-P.v*wedge E.b E.z := by
  simp only [numerator,separator,wedge,Prefix.drops]
  constructor <;> ring

theorem Entry.correction_eq (hc : E.cubic P = 0) (hd : E.separator P ≠ 0)
    (hp : E.p ≠ 0) : E.correction P = E.secondCubic P/(2*E.p*E.separator P) := by
  unfold correction ratio secondCubic
  unfold cubic at hc
  field_simp
  linear_combination P.h*E.p*hc

theorem Entry.cubic_low (hc : E.cubic P = 0) (hd : E.separator P ≠ 0)
    (hh : P.h ≠ 0) : E.error P (E.ratio P) = C (E.correction P)*X^3 := by
  have h (u b z : ℝ) (he : b*E.numerator P-z*E.separator P=-u*wedge E.b E.z) :
      z-E.ratio P*b+u/2*E.p*(E.ratio P)^2 = 0 := by
    unfold ratio
    unfold cubic at hc
    field_simp
    linear_combination u*hc - 2*E.separator P*he
  rw [error_formula P hh,h P.u _ _ (E.separation P).1,h P.v _ _ (E.separation P).2]
  simp only [Prefix.low,zero_div,map_zero,zero_mul,zero_add,correction]

theorem cubic_mark (hh : P.h ≠ 0) (hp : 0 < E.p) (hd : E.separator P ≠ 0)
    (hc : E.cubic P = 0) (h : squareAt P F G t E) :
    mark P (F+C (E.correction P)*X^3) G t := by
  rw [← Entry.cubic_low hc hd hh]
  exact repaired P hh hp _ h

end
end StructureCompetition.PencilSelection
