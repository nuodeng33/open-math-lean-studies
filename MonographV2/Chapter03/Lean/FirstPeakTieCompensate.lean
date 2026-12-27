import FirstPeakTieAffine
import FirstPeakTieTargets
import FirstPeakCubic
import FirstPoleQRead

/-! Pair the affine slope with its cubic row before multiplying by a divergent constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Tie
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K}

def excess (d : Division K) (w : RowInput K) (i : ℕ) :=
  let Q := d.Y/ₘd.T
  let U := wbar d.V d.W
  w.x*((shiftR2 Q d.V U).coeff i+w.x*(shiftR3 Q d.V U).coeff i)-shiftLin w.s w.r U i

def drift (d : Division K) (w : RowInput K) (i : ℕ) :=
  d.projected i-d.projected 10*(d.V.coeff (i-2)-d.V.coeff 6*d.V.coeff i)-
    d.ninth*d.V.coeff (i-1)+d.projected 11*(d.V.coeff 5*d.V.coeff i-d.V.coeff (i-3))+
    w.c*w.x*(first d i+excess d w i)

theorem paired (h : Model v Y w) (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    let d := point Y w
    0=drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0) := by
  let d := point Y w
  let P := pOf d.Y d.T
  let Q := d.Y/ₘd.T
  let U := wbar d.V d.W
  have ok : SectionOK Y w d.T := sectionT_ok h.center w
  have h9 : P.coeff 9=d.V.coeff 6*P.coeff 11 := by
    rw [show P.coeff 9=_ from ok.P9,show P.coeff 11=_ from ok.P11,mul_assoc]
    rfl
  have a : 0=d.projected i+w.c*((2*(w.s*d.V.coeff (i-2)+w.r*d.V.coeff (i-1))-
      P.coeff i-2*w.t*d.L.coeff i-(2*w.s*d.V.coeff 6-P.coeff 8)*d.V.coeff i)+
      (if i=3 then w.t*P.coeff 11 else 0)) := affine h i (by omega)
  have b : 0=(shiftR0 Q d.V).coeff i+w.x*first d i+
      w.x^2*(shiftR2 Q d.V U).coeff i+w.x^3*(shiftR3 Q d.V U).coeff i+
      (d.L.coeff i-(if i=3 then P.coeff 11 else 0))*w.u-w.x*shiftLin w.s w.r U i :=
    cubic_row h.center w h.solve i hi
  have e : (shiftR0 Q d.V).coeff i=
      P.coeff i-(P.coeff 11*d.V.coeff (i-3)+(P.coeff 8-P.coeff 11*d.V.coeff 5)*d.V.coeff i) :=
    slot_R0 h.center ok.cent ok.P10 h9 i (by omega)
  rw [e] at b
  obtain ⟨e11,e10,e9,_⟩ := upper h
  change d.projected 11=w.c*P.coeff 11 at e11
  change d.projected 10= -(2*(w.c*w.s)) at e10
  change d.ninth= -(2*(w.c*w.r)) at e9
  change 0=drift d w i+w.c*(w.u-2*w.t)*d.L.coeff i+
      d.projected 11*(if i=3 then w.t-w.u else 0)
  rw [drift,e10,e9,e11,excess]
  dsimp only [Q,U] at b ⊢
  by_cases i3 : i=3
  · rw [ite_eq_left i3] at a b ⊢
    linear_combination a+w.c*b
  rw [ite_eq_right i3] at a b ⊢
  linear_combination a+w.c*b

theorem negligible [Algebra PencilField K] (h : Model v Y w) (hc : CenteredAtZero v)
    (hx : v w.x<1) (hs : v w.s<1) (hr : v w.r<1)
    (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : v (excess (point Y w) w i)<1 := by
  let g := parityGrade v 1
  let d := point Y w
  let U := wbar d.V d.W
  have lift {P : K[X]} (b : ∀ j, v (P.coeff j)≤1) : g.Good P :=
    fun j => ⟨b j,fun _ => b j⟩
  obtain ⟨t,k,a,_⟩ := h.all_integral hc
  obtain ⟨_,_,c2,c3,u⟩ := graded_four g h.center (section_center Y w)
    h.gradeY (lift t) (lift k) (lift a)
  have e : v (shiftLin w.s w.r U i)<1 := by
    rcases hi with rfl|rfl|rfl
    · exact hs
    · exact hr
    exact v.map_add_lt (Six.small_times v hs (u 1).1) (Six.small_times v hr (u 2).1)
  exact v.map_sub_lt (Six.small_times v hx
    (v.map_add_le (c2 i).1 (Six.times_bounded v hx.le (c3 i).1))) e

#print axioms paired
#print axioms negligible
end Tie
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
