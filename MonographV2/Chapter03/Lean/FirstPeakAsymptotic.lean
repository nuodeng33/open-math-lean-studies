import FirstPeakConstant
import FirstPeakLow

/-! At an unbounded constant shift the affine slope must vanish modulo
the maximal ideal. All other low coefficients in the divisor are
assumed integral in this lemma. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Model
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K} (h : Model v Y w)
include h

theorem main_value (c : K) :
    let T := sectionT Y w
    let W := wOf Y T
    main T (vOf Y T) W (lOf Y T) (pOf Y T) (Y%ₘT) w.t c w.s w.r =
      Y%ₘdFactor T W w.t c w.s w.r := by
  let T := sectionT Y w
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  exact (SecondPole.three_low_slots h.center ok.cent ok.L7 ok.P10 h9 w.t c w.s w.r).2.2.2.symm

variable [Algebra PencilField K] (hc : CenteredAtZero v)
    (ht : v w.t≤1) (hs : v w.s≤1) (hr : v w.r≤1)
include hc ht hs hr

theorem constant_zero (j : ℕ) :
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    v (cut V j (Y%ₘdFactor T W w.t 0 w.s w.r))≤1 := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let g := parityGrade v 1
  obtain ⟨t0,v0,w0,_⟩ := h.all_integral hc
  have full {P : K[X]} (b : ∀ j,v (P.coeff j)≤1) : g.Good P := fun j => ⟨b j,fun _=>b j⟩
  have k : g.pure 0 w.t := ⟨ht,fun _=>ht⟩
  have s : g.pure 2 w.s := ⟨hs,fun _=>hs⟩
  have r : g.pure 1 w.r := ⟨hr,fun _=>hr⟩
  have d : g.Good (dFactor T W w.t 0 w.s w.r) := by
    unfold dFactor
    refine g.good_add (g.good_add (g.good_add (g.good_add (full t0)
      (g.good_mul (g.constant k) (full w0))) (g.mono s)) ?_) (g.constant (g.zero 0))
    simpa only [pow_one] using g.mono r
  have hw := w_top h.center (section_center Y w)
  have hd := dFactor_center (section_center Y w) hw w.t 0 w.s w.r
  have rem := (g.good_div_mod _ _ h.gradeY d hd.monic (by rw [hd.degree])).2
  exact (bounded_cut v 1 V _ j (full v0) rem).1

theorem slope_small (hc' : 1<v w.c) (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5) :
    let T := sectionT Y w
    let V := vOf Y T
    v (cut V i (delta V (lOf Y T) (pOf Y T) w.t w.s w.r))<1 := by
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
  rw [map_mul] at bound
  change v (cut V i (delta V L P w.t w.s w.r))<1
  by_contra! b
  exact (not_lt_of_ge bound) (hc'.trans_le (le_mul_of_one_le_right zero_le b))

#print axioms main_value
#print axioms constant_zero
#print axioms slope_small
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Model
