import FirstPeakTransport
import SecondFiniteReciprocalLeading
import SixthBranchFreeSection

/-! The first two reversed quotient slots hold over every rational algebra, regardless of the lower displacements. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

theorem reversed {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) (p : R) :
    let d := trial Y w p
    d.rev 0 6=3*Y.coeff 30-8*w.a ∧ d.rev 0 5=3*Y.coeff 29-8*w.b := by
  let d := trial Y w p
  let U := wbar d.V d.W
  have ht : Centered d.T 12 := prefix_top Y w p
  have hv : Centered d.V 8 := v_top hy ht
  have hw : Centered d.W 4 := w_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have hd : Centered d.D 12 := dFactor_center ht hw _ _ _ _
  have hq : Centered d.Q 20 := div_centered hy hd (by decide) (by decide)
  have hm : Centered (Y/ₘd.T) 20 := div_centered hy ht (by decide) (by decide)
  have top : (d.D-d.T).natDegree≤4 := dFactor_delta_bound hw _ _ _ _
  have a : d.T.coeff 10=w.a := (free_high Y w p).1
  have b : d.T.coeff 9=w.b := (free_high Y w p).2.1
  have e10 := coeff_eq_zero_above top (by decide : 4<10)
  have e9 := coeff_eq_zero_above top (by decide : 4<9)
  rw [coeff_sub,a,sub_eq_zero] at e10
  rw [coeff_sub,b,sub_eq_zero] at e9
  have q := finite_centered_div_offset23 hy hd (by decide) (by decide)
  have m := finite_centered_div_offset23 hy ht (by decide) (by decide)
  have v := finite_centered_div_offset23 hm ht (by decide) (by decide)
  have l := finite_centered_div_offset23 ht hv (by decide) (by decide)
  change d.Q.coeff 18=Y.coeff 30-d.D.coeff 10 ∧ d.Q.coeff 17=Y.coeff 29-d.D.coeff 9 at q
  change (Y/ₘd.T).coeff 18=Y.coeff 30-d.T.coeff 10 ∧
    (Y/ₘd.T).coeff 17=Y.coeff 29-d.T.coeff 9 at m
  change d.V.coeff 6=(Y/ₘd.T).coeff 18-d.T.coeff 10 ∧
    d.V.coeff 5=(Y/ₘd.T).coeff 17-d.T.coeff 9 at v
  change d.W.coeff 2=d.T.coeff 10-d.V.coeff 6 ∧ d.W.coeff 1=d.T.coeff 9-d.V.coeff 5 at l
  have u2 : U.coeff 2=d.V.coeff 6-d.W.coeff 2 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have u1 : U.coeff 1=d.V.coeff 5-d.W.coeff 1 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have z := second_finite_reciprocal_leading hq hv hu w.a w.b (Y.coeff 30) (Y.coeff 29)
    (by rw [q.1,e10]) (by rw [q.2,e9])
    (by rw [v.1,m.1,a];ring) (by rw [v.2,m.2,b];ring)
    (by rw [u2,l.1,v.1,m.1,a];ring) (by rw [u1,l.2,v.2,m.2,b];ring)
  change d.rev 0 6=_ ∧ d.rev 0 5=_
  simp only [Division.rev,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,zero_add]
  exact ⟨z.1,z.2.1⟩

#print axioms reversed
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
