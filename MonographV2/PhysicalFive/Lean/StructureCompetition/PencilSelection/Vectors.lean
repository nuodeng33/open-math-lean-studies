module

public import StructureCompetition.PencilSelection.Directional

/-!
# Two-dimensional reductions of the low three square entries

PENCIL-SELECTION.md §§1–2 and TWO-MARK-PROJECTION.md §1.
The two projected entries and the remaining scalar are in half
square coordinates. All corrections are ordinary polynomials in D.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev Pair := ℝ × ℝ

def wedge (x y : Pair) : ℝ := x.1*y.2-x.2*y.1
def crossTerm (x : Pair) : ℝ := x.1*x.2
def cLeft (x y z : Pair) : ℝ := wedge z y / wedge x y
def cRight (x y z : Pair) : ℝ := wedge x z / wedge x y

theorem solve_pair {x y : Pair} (h : wedge x y ≠ 0) (z : Pair) :
    cLeft x y z • x + cRight x y z • y = z := by
  ext <;> simp only [cLeft,cRight,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> field_simp <;> unfold wedge <;> ring

theorem left_pair {x y : Pair} (h : wedge x y ≠ 0) (a b : ℝ) :
    cLeft x y (a • x+b • y) = a := by
  rw [cLeft,div_eq_iff h]
  simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem right_pair {x y : Pair} (h : wedge x y ≠ 0) (a b : ℝ) :
    cRight x y (a • x+b • y) = b := by
  rw [cRight,div_eq_iff h]
  simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

def Prefix.displacement (P : Prefix) : Pair := (P.u/P.h,P.v/P.h)

def correct (P : Prefix) (l : Pair) (w : ℝ) : ℝ[X] :=
  P.low (-(l.1 + P.displacement.1*w)/2) (-(l.2 + P.displacement.2*w)/2) (-w/2)

theorem correct_mem (P : Prefix) (l : Pair) (w : ℝ) : correct P l w ∈ P.D :=
  low_mem _ _ _ _

theorem correct_scale (P : Prefix) (l : Pair) (w t : ℝ) :
    correct P (t • l) (t*w) = C t * correct P l w := by
  simp only [correct,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show -(t*l.1+P.displacement.1*(t*w))/2 = t*(-(l.1+P.displacement.1*w)/2) by ring,
    show -(t*l.2+P.displacement.2*(t*w))/2 = t*(-(l.2+P.displacement.2*w)/2) by ring,
    show -(t*w)/2 = t*(-w/2) by ring]
  simp only [Prefix.low,map_mul]
  ring

structure Entry where
  p : ℝ
  b : Pair
  z : Pair
  w : ℝ

def Entry.rows (E : Entry) : Rows :=
  ⟨E.p,2*E.b.1,2*E.b.2,2*E.z.1,2*E.z.2,2*E.w⟩

def Entry.gap (E : Entry) := crossTerm E.b/E.p - E.w

def Entry.line (E : Entry) (P : Prefix) (s : ℝ) :=
  s • E.b - E.z - E.gap • P.displacement

def Entry.height (E : Entry) (P : Prefix) (s : ℝ) :=
  E.gap - P.h/2 * E.p * s^2

def Entry.error (E : Entry) (P : Prefix) (s : ℝ) :=
  correct P (E.line P s) (E.height P s)

theorem error_mem (P : Prefix) (E : Entry) (s : ℝ) : E.error P s ∈ P.D := correct_mem _ _ _

theorem error_formula (P : Prefix) (hh : P.h ≠ 0) (E : Entry) (s : ℝ) :
    E.error P s = P.low
      ((E.z.1-s*E.b.1 + P.u/2 * E.p * s^2)/2)
      ((E.z.2-s*E.b.2 + P.v/2 * E.p * s^2)/2)
      ((E.w-crossTerm E.b/E.p + P.h/2 * E.p * s^2)/2) := by
  simp only [Entry.error,correct,Entry.line,Entry.height,Entry.gap,Prefix.displacement,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  congr 1
  · rw [div_mul_eq_mul_div]
    field_simp
    ring
  · rw [div_mul_eq_mul_div]
    field_simp
    ring
  ring

end
end StructureCompetition.PencilSelection
