module

public import StructureCompetition.PencilSelection.CubicRepair

/-!
# Simplicity in the finite cubic test

ONE-DIRECTION.md §2. Differentiate the test before dividing by the
known root at the origin. At a nonzero zero the resulting derivative
also certifies simplicity after that division.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Chart.velocity (D : Chart) (P : Prefix) (t : ℝ) : Entry :=
  let h := D.top P
  ⟨D.linear.p+2*t*h.p,D.linear.b+(2*t) • h.b,
    D.linear.z+(2*t) • h.z,D.linear.w+2*t*h.w⟩

def Entry.cubicSlope (E H : Entry) (P : Prefix) :=
  H.p*(E.numerator P)^2 + E.p*(2*E.numerator P * H.numerator P) +
    2*(wedge H.b E.z + wedge E.b H.z)*E.separator P +
    2*wedge E.b E.z*H.separator P

theorem quadratic_velocity (a b c t : ℝ) :
    HasDerivAt (fun x => a+x*b+x^2*c) (b+2*t*c) t := by
  convert (((hasDerivAt_id' t).mul_const b).const_add a).add
    (((hasDerivAt_id' t).pow 2).mul_const c) using 1
  norm_num

theorem Chart.cubic_derivative (D : Chart) (P : Prefix) (t : ℝ) :
    HasDerivAt (fun x => (D.fiber P x).cubic P)
      ((D.fiber P t).cubicSlope (D.velocity P t) P) t := by
  let E := D.fiber P
  let H := D.velocity P t
  have hp : HasDerivAt (fun x => (E x).p) H.p t := quadratic_velocity ..
  have hb : HasDerivAt (fun x => (E x).b.1) H.b.1 t := quadratic_velocity ..
  have hc : HasDerivAt (fun x => (E x).b.2) H.b.2 t := quadratic_velocity ..
  have hx : HasDerivAt (fun x => (E x).z.1) H.z.1 t := quadratic_velocity ..
  have hy : HasDerivAt (fun x => (E x).z.2) H.z.2 t := quadratic_velocity ..
  have hN : HasDerivAt (fun x => (E x).numerator P) (H.numerator P) t :=
    (hx.mul_const P.v).sub (hy.mul_const P.u)
  have hD : HasDerivAt (fun x => (E x).separator P) (H.separator P) t :=
    (hb.mul_const P.v).sub (hc.mul_const P.u)
  have hW : HasDerivAt (fun x => wedge (E x).b (E x).z)
      (wedge H.b (E t).z+wedge (E t).b H.z) t := by
    convert (hb.mul hy).sub (hc.mul hx) using 1
    · rfl
    unfold wedge
    ring
  convert (hp.mul (hN.pow 2)).add ((hW.const_mul 2).mul hD) using 1
  · rfl
  change (E t).cubicSlope H P = _
  simp only [Entry.cubicSlope,Pi.pow_apply,show 2-1=1 from rfl,pow_one,Nat.cast_ofNat]
  ring

end
end StructureCompetition.PencilSelection
