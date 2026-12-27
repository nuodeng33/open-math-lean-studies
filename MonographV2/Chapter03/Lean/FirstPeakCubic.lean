import FirstPeakCramer
import FirstPeakNeutral
import FirstPoleFinite
import FirstPoleLeading

/-! The three quotient columns in arbitrary scaled coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

variable {K : Type} [Field K] [CharZero K]

theorem cubic_row {Y : K[X]} (hy : Centered Y 32) (w : RowInput K) (zero : rows Y w=0)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    let P := pOf Y T
    let L := lOf Y T
    0=(shiftR0 Q V).coeff j+w.x*(shiftR1 Q V U).coeff j+
      w.x^2*(shiftR2 Q V U).coeff j+w.x^3*(shiftR3 Q V U).coeff j+
      (L.coeff j-(if j=3 then P.coeff 11 else 0))*w.u-w.x*shiftLin w.s w.r U j := by
  have hz : (secS Y w).coeff j=0 := by
    rcases hj with rfl|rfl|rfl
    · exact congrFun zero 1
    · exact congrFun zero 2
    · exact congrFun zero 3
  have hs := cubic_shift hy w j hj
  rw [hz] at hs
  let zeroRow := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let U := wbar V (wOf Y T)
  have ht : Centered T 12 := section_center Y w
  have hQ : Centered Q 20 := div_centered hy ht (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have hq : secQuot Y zeroRow=Q := by
    change Y/ₘ(T+C 0*wOf Y T+C 0*X^2+C 0*X+C 0)=Y/ₘT
    simp only [map_zero,zero_mul,add_zero]
  have hc : secC Y zeroRow=V-C w.x*U := by
    change V-(C w.x*U+C 0)=V-C w.x*U
    rw [map_zero,add_zero]
  dsimp only at hs
  rw [secS,hq,hc,variable_octic_high hQ.degree.le hv hu w.x j (by omega)] at hs
  exact hs

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    [Algebra PencilField K] {Y : K[X]} {w : RowInput K}
    (h : Model v Y w) (hc : CenteredAtZero v)
include h hc

theorem Model.cubic_line (hs : v w.s≤1) (hr : v w.r≤1) (j : ℕ)
    (hj : j=6 ∨ j=5 ∨ j=3) :
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    let P := pOf Y T
    let L := lOf Y T
    Line v w.x w.u ((shiftR3 Q V U).coeff j)
      (L.coeff j-(if j=3 then P.coeff 11 else 0)) := by
  let g := parityGrade v 1
  have lift {P : K[X]} (b : ∀ i, v (P.coeff i)≤1) : g.Good P :=
    fun i => ⟨b i,fun _ => b i⟩
  obtain ⟨t,d,a,l,p,_⟩ := h.all_integral hc
  obtain ⟨c0,c1,c2,c3,u⟩ := graded_four g h.center (section_center Y w)
    h.gradeY (lift t) (lift d) (lift a)
  have s := graded_shift g (s:=w.s) (r:=w.r) ⟨hs,fun _ => hs⟩ ⟨hr,fun _ => hr⟩ u j hj
  refine make_line v (c3 j).1 (v.map_sub_le (l j) ?_) (c0 j).1 (c1 j).1 (c2 j).1 s.1
    (cubic_row h.center w h.solve j hj)
  split
  · exact p 11
  rw [map_zero]
  exact zero_le

theorem Model.lines (hs : v w.s≤1) (hr : v w.r≤1) :
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let L := lOf Y T
    Line v w.x w.u (V.coeff 6-2*W.coeff 2) w.f ∧
    Line v w.x w.u (V.coeff 5-2*W.coeff 1) w.g ∧
    Line v w.x w.u (2*(V.coeff 5-W.coeff 1)*(V.coeff 6-W.coeff 2)-V.coeff 3)
      (L.coeff 3-P.coeff 11) := by
  obtain ⟨t,a,b,c,d,_⟩ := top_three h.center (section_center Y w)
  have ok := sectionT_ok h.center w
  have h6 := h.cubic_line hc hs hr 6 (by decide)
  have h5 := h.cubic_line hc hs hr 5 (by decide)
  have h3 := h.cubic_line hc hs hr 3 (by decide)
  dsimp only at h6 h5 h3
  rw [t,ite_eq_right (by decide),sub_zero,ok.L6] at h6
  rw [a,ite_eq_right (by decide),sub_zero,ok.L5] at h5
  rw [b,c,d,ite_eq_left rfl] at h3
  exact ⟨h6,h5,h3⟩

#print axioms cubic_row
#print axioms Model.cubic_line
#print axioms Model.lines
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
