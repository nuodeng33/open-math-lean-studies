import FirstPeakTrace
import FirstPeakSlopeThird

/-! Exact affine identities in the constant for the original two displacements. -/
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
def point (Y : K[X]) (w : RowInput K) :=
  input Y (sectionT Y w) (stub w w.t 0 w.s w.r) (entry Y w)
variable (h : Model v Y w)
include h

theorem affine (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    let d := point Y w
    0=d.projected i+w.c*(coefficient d i+(if i=3 then w.t*entry Y w else 0)) := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hv : Centered V 8 := v_top h.center ok.cent
  have hw : Centered W 4 := w_top h.center ok.cent
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound h.center ok.cent))
      ok.L7 (by decide)
  have eq : cut V i (main T V W L P (Y%ₘT) w.t w.c w.s w.r)=
      cut V i (main T V W L P (Y%ₘT) w.t 0 w.s w.r)+w.c*
        (cut V i (delta V L P w.t w.s w.r)+(if i=3 then w.t*P.coeff 11 else 0)) := by
    by_cases e : i=3
    · subst i
      rw [ite_eq_left rfl]
      exact main_cut_three _ _ _ _ _ _ _ hv hw
    rw [ite_eq_right e,add_zero]
    exact main_cut _ _ _ _ _ _ _ _ (by omega) hv hw
  have val (c : K) :
      main T V W L P (Y%ₘT) w.t c w.s w.r = Y%ₘdFactor T W w.t c w.s w.r :=
    h.main_value c
  have z : cut V i (Y%ₘdFactor T W w.t w.c w.s w.r)=0 := h.projected i hi
  rw [val,val,z,delta_cut _ _ _ _ _ (by omega) hv hl] at eq
  exact eq

theorem upper :
    let d := point Y w
    d.projected 11=w.c*d.P ∧
    d.projected 10= -(2*(w.c*w.s)) ∧
    d.ninth= -(2*(w.c*w.r)) ∧
    d.seventh= -(w.c*w.x)*d.J := by
  let d := point Y w
  let P := pOf d.Y d.T
  have ok : SectionOK Y w d.T := sectionT_ok h.center w
  have hv : Centered d.V 8 := v_top h.center ok.cent
  have l : d.L.natDegree≤6 := degree_drop_of_coeff
    (Nat.le_of_lt_succ (show d.L.natDegree<8 from l_bound h.center ok.cent)) ok.L7 (by decide)
  have l7 : d.L.coeff 7=0 := ok.L7
  have v7 : d.V.coeff 7=0 := hv.prev (by decide)
  have p10 : P.coeff 10=0 := ok.P10
  have p9 : P.coeff 9=d.V.coeff 6*P.coeff 11 := by
    rw [show P.coeff 9=_ from ok.P9,show P.coeff 11=_ from ok.P11,mul_assoc]
    rfl
  have eq (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) :
      0=d.projected i+w.c*(2*(w.s*d.V.coeff (i-2)+w.r*d.V.coeff (i-1))-
        P.coeff i-2*w.t*d.L.coeff i-(2*w.s*d.V.coeff 6-P.coeff 8)*d.V.coeff i) := by
    have e := affine h i (by omega)
    dsimp only at e
    rw [ite_eq_right (by omega),add_zero] at e
    exact e
  have a := eq 11 (by decide)
  have b := eq 10 (by decide)
  have c := eq 9 (by decide)
  have g := eq 7 (by decide)
  simp only [Nat.reduceSub,hv.top,v7,p10,p9,l7,
    coeff_eq_zero_above hv.degree.le (by decide : 8<9),
    coeff_eq_zero_above hv.degree.le (by decide : 8<10),
    coeff_eq_zero_above hv.degree.le (by decide : 8<11),
    coeff_eq_zero_above l (by decide : 6<9),coeff_eq_zero_above l (by decide : 6<10),
    coeff_eq_zero_above l (by decide : 6<11),mul_zero,mul_one,sub_zero,add_zero,
    zero_add,zero_sub] at a b c g
  have j : w.x*d.J-(d.V.coeff 4*P.coeff 11-P.coeff 7)=0 :=
    (Constant.seventh_identity h.center w).symm.trans (congrFun h.solve 0)
  have q11 : d.projected 11=w.c*P.coeff 11 := by linear_combination -a
  have q10 : d.projected 10= -(2*(w.c*w.s)) := by linear_combination -b
  have q9 : d.ninth= -(2*(w.c*w.r)) := by
    rw [Division.ninth,Division.A,q11]
    linear_combination -c
  refine ⟨q11,q10,q9,?_⟩
  change d.seventh= -(w.c*w.x)*d.J
  rw [Division.seventh,Division.A,Division.B,q9,q10,q11]
  linear_combination -g+w.c*j

#print axioms affine
#print axioms upper
end Tie
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
