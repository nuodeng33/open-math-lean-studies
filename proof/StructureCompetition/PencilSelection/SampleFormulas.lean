module

public import StructureCompetition.PencilSelection.SampleInverse

/-!
# The evaluation matrix as a function of the eleven readings

ONE-DIRECTION-SHARED.md §3. Both homogeneous tests can be applied
before choosing either input. The second test is a determinant of
three quadratic coefficient rows.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {R : Type*} [CommRing R]

def FullTrace.combine (p q : FullTrace R) (u v : R) : FullTrace R :=
  ⟨⟨u*p.m+v*q.m,u*p.a+v*q.a,u*p.b+v*q.b,u*p.c+v*q.c,u*p.d+v*q.d,
    u*p.p+v*q.p,u*p.i+v*q.i,u*p.j+v*q.j,u*p.x+v*q.x,u*p.y+v*q.y⟩,u*p.z+v*q.z⟩

def FullTrace.pass (p : FullTrace R) (w : FullGauge R) : Prop :=
  obstruction w.toGauge p.toTrace = 0 ∧ cubicTest w p = 0

theorem product_pass (w : FullGauge R) (r s a b c d e f g h : R) :
    (productTrace w r s a b c d e f g h).pass w :=
  ⟨obstruction_zero w.toGauge r s a b c d e f g h,cubicTest_zero w r s a b c d e f g h⟩

def wideLine (p q : FullTrace ℝ) : FullTrace ℝ[X] :=
  ⟨onLine p.toTrace q.toTrace,ray p.z q.z⟩

def wideGauge (w : FullGauge ℝ) : FullGauge ℝ[X] :=
  ⟨castGauge w.toGauge,C w.w₅,C w.k₃⟩

def primary (w : FullGauge ℝ) (p q : FullTrace ℝ) :=
  obstruction (castGauge w.toGauge) (onLine p.toTrace q.toTrace)

def secondary (w : FullGauge ℝ) (p q : FullTrace ℝ) :=
  cubicTest (wideGauge w) (wideLine p q)

variable (w : FullGauge ℝ) (p q : FullTrace ℝ)

theorem primary_eval (t : ℝ) : (primary w p q).eval t =
    obstruction w.toGauge (p.combine q 1 t).toTrace := by
  simp only [primary,obstruction,eliminate,side,castGauge,onLine,ray,
    FullTrace.combine,one_mul,eval_add,eval_sub,eval_mul,
    eval_pow,eval_neg,eval_X,eval_C,eval_ofNat]

theorem secondary_eval (t : ℝ) : (secondary w p q).eval t = cubicTest w (p.combine q 1 t) := by
  simp only [secondary,cubicTest,threeSides,lastSide,side,wideGauge,wideLine,
    castGauge,onLine,ray,FullTrace.combine,one_mul,eval_add,eval_sub,eval_mul,
    eval_pow,eval_neg,eval_X,eval_C,eval_ofNat]

theorem FullTrace.zero : p.combine q 1 0 = p := by
  simp [FullTrace.combine]

theorem primary_degree : (primary w p q).natDegree ≤ 7 := by
  dsimp only [primary,obstruction,eliminate,side,castGauge,onLine,ray]
  compute_degree!

theorem secondary_degree : (secondary w p q).natDegree ≤ 5 := by
  dsimp only [secondary,cubicTest,threeSides,lastSide,side,wideGauge,wideLine,
    castGauge,onLine,ray]
  compute_degree!

end
end StructureCompetition.PencilSelection
