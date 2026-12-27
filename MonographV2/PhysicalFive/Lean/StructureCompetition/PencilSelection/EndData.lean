module

public import StructureCompetition.PencilSelection.Reciprocal

/-!
# Finite-root data at a chosen projective shift

PENCIL-SELECTION.md (2) and TWO-MARK-PROJECTION.md (8).
Use x for the first original position and y=p(x)b as the second
reciprocal position. This choice keeps the shift out of the root
polynomial, including at shifts that are themselves roots.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Chart.mass (D : Chart) (P : Prefix) (x : ℝ) :=
  crossTerm (D.fiber P x).b

def Chart.det (D : Chart) (P : Prefix) (x : ℝ) :=
  wedge (D.fiber P x).b D.beta

def Chart.alpha (D : Chart) (P : Prefix) (x : ℝ) :=
  -(D.mass P x) * wedge (D.fiber P x).b P.displacement / D.det P x

def Chart.nu (D : Chart) (P : Prefix) (x : ℝ) :=
  -(D.mass P x) * wedge D.beta P.displacement / D.det P x

def Chart.j (D : Chart) (P : Prefix) (x : ℝ) :=
  D.mass P x-P.h/2*(D.nu P x)^2+P.h*D.r*D.alpha P x

structure GoodRoot (D : Chart) (P : Prefix) (a : ℝ) : Prop where
  root : (D.fiber P a).p = 0
  simple : 2*a + D.linear.p ≠ 0
  det : D.det P a ≠ 0
  alpha : D.alpha P a ≠ 0
  j : D.j P a ≠ 0

def Chart.other (D : Chart) (P : Prefix) (x b : ℝ) := (D.fiber P x).p*b

def Chart.den (D : Chart) (P : Prefix) (τ x b : ℝ) := 1-τ*D.other P x b

def Chart.rhs (D : Chart) (P : Prefix) (τ x b : ℝ) : Pair :=
  let E := D.fiber P x
  let y := D.other P x b
  E.p • (E.z - E.w • P.displacement) + D.mass P x • P.displacement +
    (E.p*(x-τ)/D.den P τ x b) • D.edgeLine P y

def Chart.firstScale (D : Chart) (P : Prefix) (τ x b : ℝ) :=
  cLeft (D.fiber P x).b (D.rev P (D.other P x b)).b (D.rhs P τ x b)

def Chart.lastScale (D : Chart) (P : Prefix) (τ x b : ℝ) :=
  -cRight (D.fiber P x).b (D.rev P (D.other P x b)).b (D.rhs P τ x b) *
    D.den P τ x b / (x-τ)

def Chart.remaining (D : Chart) (P : Prefix) (τ x b : ℝ) :=
  let E := D.fiber P x
  let y := D.other P x b
  let u := D.firstScale P τ x b
  let v := D.lastScale P τ x b
  D.den P τ x b * (D.mass P x-E.p*E.w-P.h/2*u^2) -
    (x-τ)*(E.p*D.edgeHeight P y - P.h/2*(D.rev P y).p*(2*D.r*v+b*v^2))

variable {D : Chart} {P : Prefix} {a : ℝ}

theorem GoodRoot.other_zero (h : GoodRoot D P a) (b : ℝ) : D.other P a b = 0 := by
  rw [Chart.other,h.root,zero_mul]

theorem GoodRoot.den_one (h : GoodRoot D P a) (τ b : ℝ) : D.den P τ a b = 1 := by
  rw [Chart.den,h.other_zero,mul_zero,sub_zero]

theorem GoodRoot.rhs (h : GoodRoot D P a) (τ b : ℝ) :
    D.rhs P τ a b = D.mass P a • P.displacement := by
  simp [Chart.rhs,h.root]

theorem GoodRoot.first (h : GoodRoot D P a) (τ b : ℝ) :
    D.firstScale P τ a b = D.nu P a := by
  rw [Chart.firstScale,h.other_zero,reverse_at_zero,h.rhs]
  simp only [Chart.nu,Chart.det,Chart.top,cLeft,wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem GoodRoot.last (h : GoodRoot D P a) (τ b : ℝ) :
    D.lastScale P τ a b = D.alpha P a/(a-τ) := by
  rw [Chart.lastScale,h.other_zero,reverse_at_zero,h.rhs,h.den_one]
  simp only [Chart.alpha,Chart.det,Chart.top,cRight,wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem GoodRoot.affine (h : GoodRoot D P a) {τ : ℝ} (hd : a-τ ≠ 0) (b : ℝ) :
    D.remaining P τ a b = P.h*(D.alpha P a)^2/(2*(a-τ))*b+D.j P a := by
  simp only [Chart.remaining,h.other_zero,h.first,h.last,h.den_one,h.root,zero_mul,
    reverse_at_zero,Chart.j,Chart.top]
  field_simp
  ring

end
end StructureCompetition.PencilSelection
