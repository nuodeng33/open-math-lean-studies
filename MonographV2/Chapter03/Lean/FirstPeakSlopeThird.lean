import FirstPeakAsymptotic

/-! At slot three the correction from the last quotient contributes t P₁₁. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

variable {K : Type} [Field K]

theorem main_cut_three {T V W : K[X]} (L P O : K[X]) (t c s r : K)
    (hv : Centered V 8) (hw : Centered W 4) :
    cut V 3 (main T V W L P O t c s r)=
      cut V 3 (main T V W L P O t 0 s r)+c*(cut V 3 (delta V L P t s r)+t*P.coeff 11) := by
  let B := small 0 s r
  let E := C t*W+B
  let D := dFactor T W t 0 s r
  let p := P.coeff 11
  let J := C (-(t*p))*X^3+C (-(s*p))*X+C (s^2-t*(P.coeff 8-V.coeff 5*p)-r*p)
  let H := C (t^2)*W+C (2*t)*B
  have eb : small c s r=B+C c := by simp [B,small]
  have ed : dFactor T W t c s r=D+C c := by simp [D,dFactor]
  have ee : C t*W+small c s r=E+C c := by rw [eb,←add_assoc]
  have eh : C (t^2)*W+C (2*t)*small c s r=H+C (2*t)*C c := by
    rw [eb,mul_add,←add_assoc]
  have eq : main T V W L P O t c s r=main T V W L P O t 0 s r +
      C c*delta V L P t s r+C c*(C c*V)-C c*(H+C (2*t)*E+C (2*t)*C c+J) := by
    dsimp only [main]
    rw [ee,eh,eb,ed]
    exact change_aux O P D H L E V B J (C c) (C (2*t))
  have low : (H+C (2*t)*E+C (2*t)*C c+J).natDegree≤4 := by
    have b : B.natDegree≤4 := (small_bound 0 s r).trans (by decide)
    have e : E.natDegree≤4 := bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le) b
    have l : H.natDegree≤4 := bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le)
      ((natDegree_C_mul_le ..).trans b)
    have j : J.natDegree≤4 := by unfold J;compute_degree!
    exact bound_add_same (bound_add_same (bound_add_same l ((natDegree_C_mul_le ..).trans e))
      ((natDegree_C_mul_le ..).trans (by simp))) j
  have b : B.coeff 3=0 := coeff_eq_zero_above (small_bound 0 s r) (by decide)
  have low3 : cut V 3 (H+C (2*t)*E+C (2*t)*C c+J)= -(t*p) := by
    rw [cut,coeff_eq_zero_above low (by decide : 4<8),zero_mul,sub_zero]
    simp only [H,E,J,coeff_add,coeff_C_mul,b,coeff_C,coeff_X_pow,coeff_X]
    have w : W.coeff 3=0 := hw.prev (by decide)
    norm_num [w]
  have vv : cut V 3 V=0 := by rw [cut,hv.top,one_mul,sub_self]
  rw [eq,cut_sub,cut_add,cut_add,cut_scale,cut_scale,cut_scale,cut_scale,vv,low3]
  unfold p
  ring

namespace Model
variable {Γ : Type} [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K} (h : Model v Y w)
    [Algebra PencilField K] (hc : CenteredAtZero v)
    (ht : v w.t≤1) (hs : v w.s≤1) (hr : v w.r≤1)
include h hc ht hs hr

theorem slope_p (hc' : 1<v w.c) : v ((pOf Y (sectionT Y w)).coeff 11)<1 := by
  let T := sectionT Y w
  let V := vOf Y T
  let L := lOf Y T
  let P := pOf Y T
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hv : Centered V 8 := v_top h.center ok.cent
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound h.center ok.cent))
      ok.L7 (by decide)
  have a : v (cut V 11 (delta V L P w.t w.s w.r))<1 := h.slope_small hc ht hs hr hc' 11 (by decide)
  rw [delta_cut _ _ _ _ _ (by decide) hv hl] at a
  change v (2*(w.s*V.coeff 9+w.r*V.coeff 10)-P.coeff 11-2*w.t*L.coeff 11-
        (2*w.s*V.coeff 6-P.coeff 8)*V.coeff 11)<1 at a
  rw [coeff_eq_zero_above hv.degree.le (by decide : 8<9),
    coeff_eq_zero_above hv.degree.le (by decide : 8<10),
    coeff_eq_zero_above hv.degree.le (by decide : 8<11),
    coeff_eq_zero_above hl (by decide : 6<11)] at a
  simpa only [mul_zero,add_zero,sub_zero,zero_sub,Valuation.map_neg] using a

theorem slope_three (hc' : 1<v w.c) (hp : v ((pOf Y (sectionT Y w)).coeff 11)<1) :
    let T := sectionT Y w
    let V := vOf Y T
    v (cut V 3 (delta V (lOf Y T) (pOf Y T) w.t w.s w.r))<1 := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  have hv : Centered V 8 := v_top h.center (section_center Y w)
  have hw : Centered W 4 := w_top h.center (section_center Y w)
  have eq := main_cut_three (T:=T) L P (Y%ₘT) w.t w.c w.s w.r hv hw
  have val (c : K) :
      main T V W L P (Y%ₘT) w.t c w.s w.r = Y%ₘdFactor T W w.t c w.s w.r :=
    h.main_value c
  have z : cut V 3 (Y%ₘdFactor T W w.t w.c w.s w.r)=0 := h.projected 3 (by decide)
  rw [val,val,z] at eq
  have bound : v (w.c*(cut V 3 (delta V L P w.t w.s w.r)+w.t*P.coeff 11))≤1 := by
    rw [eq_neg_of_add_eq_zero_right eq.symm,Valuation.map_neg]
    exact h.constant_zero hc ht hs hr 3
  rw [map_mul] at bound
  change v (cut V 3 (delta V L P w.t w.s w.r))<1
  have a : v (cut V 3 (delta V L P w.t w.s w.r)+w.t*P.coeff 11)<1 := by
    by_contra! b
    exact (not_lt_of_ge bound) (hc'.trans_le (le_mul_of_one_le_right zero_le b))
  have p : v (w.t*P.coeff 11)<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ht).trans_lt hp
  have j := v.map_sub_lt a p
  rw [add_sub_cancel_right] at j
  exact j

#print axioms main_cut_three
#print axioms slope_p
#print axioms slope_three
end Model
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
