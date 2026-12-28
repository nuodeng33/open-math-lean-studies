module

public import StructureCompetition.PencilSelection.TwoCubics

/-!
# The two elimination tests commute with scalar extension

ONE-DIRECTION.md §3. The tests are polynomial identities over any
commutative coefficient ring. This permits evaluation of the
interpolation identity and both tests at a complex parameter.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def FullTrace.scalar (p : FullTrace R) (h : R →+* S) : FullTrace S :=
  ⟨⟨h p.m,h p.a,h p.b,h p.c,h p.d,h p.p,h p.i,h p.j,h p.x,h p.y⟩,h p.z⟩

def FullGauge.scalar (w : FullGauge R) (h : R →+* S) : FullGauge S :=
  ⟨⟨h w.w₀,h w.w₁,h w.w₂,h w.w₃,h w.w₄,h w.k₁,h w.k₂⟩,h w.w₅,h w.k₃⟩

theorem scalar_combine (h : R →+* S) (p q : FullTrace R) (a b : R) :
    (p.combine q a b).scalar h = (p.scalar h).combine (q.scalar h) (h a) (h b) := by
  simp only [FullTrace.combine,FullTrace.scalar,map_add,map_mul]

theorem scalar_primary (h : R →+* S) (w : FullGauge R) (p : FullTrace R) :
    h (obstruction w.toGauge p.toTrace) =
      obstruction (w.scalar h).toGauge (p.scalar h).toTrace := by
  simp only [obstruction,eliminate,side,FullGauge.scalar,FullTrace.scalar,
    map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]

theorem scalar_secondary (h : R →+* S) (w : FullGauge R) (p : FullTrace R) :
    h (cubicTest w p) = cubicTest (w.scalar h) (p.scalar h) := by
  simp only [cubicTest,threeSides,lastSide,side,FullGauge.scalar,FullTrace.scalar,
    map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]

theorem realAt_C (x a : ℝ) : evalRingHom x (C a) = a := eval_C

theorem realAt_X (x : ℝ) : evalRingHom x X = x := eval_X

variable (p q : FullTrace ℝ) (w : FullGauge ℝ)

theorem scalar_eval (x : ℝ) :
    (p.scalar C).scalar (evalRingHom x) = p := by
  simp only [FullTrace.scalar,realAt_C]

theorem gauge_eval (x : ℝ) : (w.scalar C).scalar (evalRingHom x) = w := by
  simp only [FullGauge.scalar,realAt_C]

def complexAt (z : ℂ) : ℝ[X] →+* ℂ := (aeval z).toRingHom

theorem complexAt_C (z : ℂ) (a : ℝ) : complexAt z (C a) = (a : ℂ) := aeval_C z a

theorem complexAt_X (z : ℂ) : complexAt z X = z := aeval_X z

theorem scalar_complex (z : ℂ) :
    (p.scalar C).scalar (complexAt z) = p.scalar Complex.ofRealHom := by
  simp only [FullTrace.scalar,complexAt_C,Complex.ofRealHom_eq_coe]

theorem gauge_complex (z : ℂ) :
    (w.scalar C).scalar (complexAt z) = w.scalar Complex.ofRealHom := by
  simp only [FullGauge.scalar,complexAt_C,Complex.ofRealHom_eq_coe]

theorem wide_as_scalar : wideLine p q = (p.scalar C).combine (q.scalar C) 1 X := by
  simp only [wideLine,onLine,ray,FullTrace.scalar,FullTrace.combine,one_mul]

end
end StructureCompetition.PencilSelection
