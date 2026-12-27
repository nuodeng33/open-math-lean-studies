import FirstPeakAsymptotic

/-! The constant times the seventh numerator remains integral, including on the ninth axis. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open MF25.ReflectionSixthPacket Source
namespace Model
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K} (h : Model v Y w)
    [Algebra PencilField K] (hc : CenteredAtZero v)
    (ht : v w.t≤1) (hs : v w.s≤1) (hr : v w.r≤1)
include h hc ht hs hr

theorem slope_product (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5) :
    let T := sectionT Y w
    let V := vOf Y T
    v (w.c*cut V i (delta V (lOf Y T) (pOf Y T) w.t w.s w.r))≤1 := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  have hv : Centered V 8 := v_top h.center (section_center Y w)
  have hw : Centered W 4 := w_top h.center (section_center Y w)
  have eq := main_cut (T:=T) L P (Y%ₘT) w.t w.c w.s w.r i (by omega) hv hw
  have val (c : K) :
      main T V W L P (Y%ₘT) w.t c w.s w.r = Y%ₘdFactor T W w.t c w.s w.r :=
    h.main_value c
  have z : cut V i (Y%ₘdFactor T W w.t w.c w.s w.r)=0 := h.projected i (by omega)
  rw [val,val,z] at eq
  have bound : v (w.c*cut V i (delta V L P w.t w.s w.r))≤1 := by
    rw [eq_neg_of_add_eq_zero_right eq.symm,Valuation.map_neg]
    exact h.constant_zero hc ht hs hr i
  exact bound

theorem product_N : v (w.c*Constant.N Y w)≤1 := by
  let T := sectionT Y w
  let V := vOf Y T
  let L := lOf Y T
  let P := pOf Y T
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hv : Centered V 8 := v_top h.center ok.cent
  have l : L.natDegree≤6 := degree_drop_of_coeff
    (Nat.le_of_lt_succ (show L.natDegree<8 from l_bound h.center ok.cent)) ok.L7 (by decide)
  have l7 : L.coeff 7=0 := ok.L7
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have p10 : P.coeff 10=0 := ok.P10
  have p9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    rw [show P.coeff 9=_ from ok.P9,show P.coeff 11=_ from ok.P11,mul_assoc]
  have eq (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) :
      v (w.c*(2*(w.s*V.coeff (i-2)+w.r*V.coeff (i-1))-P.coeff i-2*w.t*L.coeff i-
        (2*w.s*V.coeff 6-P.coeff 8)*V.coeff i))≤1 := by
    rw [←delta_cut _ _ _ _ _ (by omega) hv l]
    exact h.slope_product hc ht hs hr i (by omega)
  have a := eq 11 (by decide)
  have b := eq 10 (by decide)
  have d := eq 9 (by decide)
  have z := eq 7 (by decide)
  simp only [Nat.reduceSub,hv.top,v7,p10,p9,l7,
    coeff_eq_zero_above hv.degree.le (by decide : 8<9),
    coeff_eq_zero_above hv.degree.le (by decide : 8<10),
    coeff_eq_zero_above hv.degree.le (by decide : 8<11),
    coeff_eq_zero_above l (by decide : 6<9),coeff_eq_zero_above l (by decide : 6<10),
    coeff_eq_zero_above l (by decide : 6<11),mul_zero,mul_one,sub_zero,add_zero,
    zero_add,zero_sub] at a b d z
  have k : ∀ i, v (V.coeff i)≤1 := (h.all_integral hc).2.1
  have bd : v (V.coeff 6^2-V.coeff 4)≤1 :=
    v.map_sub_le (by rw [map_pow];exact pow_le_one₀ zero_le (k _)) (k _)
  have q := v.map_add_le (v.map_sub_le (v.map_sub_le z (Six.times_bounded v (k 6) d))
    (Six.times_bounded v (k 5) b)) (Six.times_bounded v bd a)
  change v (w.c*(V.coeff 4*P.coeff 11-P.coeff 7))≤1
  convert q using 2
  ring

#print axioms slope_product
#print axioms product_N
end Model
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
