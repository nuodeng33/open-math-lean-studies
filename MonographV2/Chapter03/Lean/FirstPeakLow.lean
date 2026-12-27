import FirstPeakNeutral
import FirstPoleProject

/-! With bounded scaled quartic, a divergent pair of low displacements
forces the two remainder pivots and the ninth coordinate to vanish in
the residue field. These statements concern the scaled equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Model
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K} (h : Model v Y w)
include h

theorem residual (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    (secRsub Y w).coeff i=0 := by
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact congrFun h.solve 4
  · exact congrFun h.solve 5
  · exact congrFun h.solve 6
  · exact congrFun h.solve 7
  · exact congrFun h.solve 8
  · exact congrFun h.solve 9
  · exact congrFun h.solve 10

theorem projected (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    cut (secV Y w) i (secR Y w)=0 := by
  have u := h.residual i hi
  have c := cut_correction (W:=secW Y w) (v_top h.center (section_center Y w))
    w.x w.u i (by omega)
  change cut (secV Y w) i (secC Y w)=0 at c
  rw [cut,(secC_center h.center w).top,one_mul] at c
  rw [secRsub,coeff_sub,coeff_C_mul,secBeta,sub_eq_zero.mp c] at u
  exact u

theorem high_zero (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9) : (secR Y w).coeff i=0 := by
  have e := h.residual i (by omega)
  rw [secRsub,coeff_sub,coeff_C_mul,
    coeff_eq_zero_above (secC_center h.center w).degree.le (by omega),mul_zero,sub_zero] at e
  exact e

variable [Algebra PencilField K] (hc : CenteredAtZero v)
    (ht : v w.t≤1) (pole : 1<size v w.s w.r)
include hc ht pole

theorem pivots :
    let W := secW Y w
    1<v w.s ∧ v w.r≤1 ∧ v w.c≤v w.s ∧ v (2*w.c-W.coeff 2*w.s)≤1 ∧
      v (w.s*W.coeff 1)≤1 := by
  let T := sectionT Y w
  let W := wOf Y T
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  have e (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9) :
      (Y%ₘdFactor T W w.t w.c w.s w.r).coeff i=0 := h.high_zero i hi
  obtain ⟨a,b,c,_⟩ := SecondPole.three_low_slots h.center ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r
  rw [e 11 (by decide)] at a
  rw [e 10 (by decide)] at b
  rw [e 9 (by decide)] at c
  obtain ⟨t0,v0,w0,l0,p0,o0⟩ := h.all_integral hc
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have z := row_bounds v T (vOf Y T) W (lOf Y T) (pOf Y T) (Y%ₘT) w.t w.c w.s w.r
    two t0 v0 w0 l0 p0 o0 ht pole ⟨a,b,c⟩
  exact lower_pivots v two z pole

theorem projected_bound (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    let T := sectionT Y w
    v (w.s*((lOf Y T).coeff i-(if i=3 then (pOf Y T).coeff 11 else 0)))≤1 := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let g := parityGrade v 1
  let u := W.coeff 2 / 2
  let d := w.c-u*w.s
  have hk : 2*u=W.coeff 2 := by unfold u;ring
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have hV : Centered V 8 := v_top h.center ok.cent
  have hW : Centered W 4 := w_top h.center ok.cent
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound h.center ok.cent))
      ok.L7 (by decide)
  obtain ⟨t0,v0,w0,l0,p0,o0⟩ := h.all_integral hc
  obtain ⟨hs,hr,_,hd,hw⟩ := h.pivots hc ht pole
  have half {z : K} (hz : v (2*z)≤1) : v z≤1 := by rwa [map_mul,two,one_mul] at hz
  have hh : v u≤1 := half (by rw [hk];exact w0 2)
  have hd' : v d≤1 := by
    apply half
    rw [show 2*d=2*w.c-W.coeff 2*w.s by unfold d;rw [←hk];ring]
    exact hd
  have full {Q : K[X]} (q : ∀ j, v (Q.coeff j)≤1) : g.Good Q := fun j => ⟨q j,fun _ => q j⟩
  obtain ⟨a,b⟩ := bounded_parts v 1 T V W L P (Y%ₘT) w.t d w.r u
    (full t0) (full v0) (full w0) (full l0) (full p0) (full o0) le_rfl ht hd' hr hh
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  have cutEq : cut V i (Y%ₘsecD Y w)=0 := h.projected i (by omega)
  have eq := (SecondPole.three_low_slots h.center ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r).2.2.2
  have split := split_remainder T V W L P (Y%ₘT) (Y%ₘsecD Y w) w.t w.c w.s w.r u eq
  dsimp only at split
  have he : 4 < i ∨ i=3 := by omega
  rw [split,cut_sub,cut_add,cut_add,cut_scale,cut_scale,cut_scale,
    cut_axis _ _ he,mul_zero,sub_zero] at cutEq
  have hcol := bound_column v 1 w.s _ _ _ i (bounded_cut v 1 V _ i (full v0) a)
    (bounded_cut v 1 V _ i (full v0) b) hs cutEq.symm
  change g.pure i (w.s*cut V i (squarePart T V W P w.t d w.r u)) at hcol
  rw [cut_square _ _ _ _ _ _ _ _ _ hT hV hW hL hk i he] at hcol
  have hmul : v (w.s*W.coeff 1*V.coeff (i-1)) ≤ 1 := Six.times_bounded v hw (v0 _)
  have out := v.map_add_le hcol.1 hmul
  change v (w.s*(L.coeff i-(if i=3 then P.coeff 11 else 0)))≤1
  rw [←Valuation.map_neg,show -(w.s*(L.coeff i-(if i=3 then P.coeff 11 else 0)))=
    w.s*((if i=3 then P.coeff 11 else 0)-L.coeff i-W.coeff 1*V.coeff (i-1))+
      w.s*W.coeff 1*V.coeff (i-1) by ring]
  exact out

theorem forced_small : v w.b<1 ∧ v w.f<1 ∧ v w.g<1 := by
  have ok := sectionT_ok h.center w
  have a := h.projected_bound hc ht pole 6 (by decide)
  have b := h.projected_bound hc ht pole 5 (by decide)
  dsimp only at a b
  rw [ite_eq_right (by decide : (6:ℕ)≠3),sub_zero,ok.L6] at a
  rw [ite_eq_right (by decide : (5:ℕ)≠3),sub_zero,ok.L5] at b
  obtain ⟨hs,_,_,_,hl⟩ := h.pivots hc ht pole
  have strict {z : K} (e : v (w.s*z)≤1) : v z<1 := by
    rw [map_mul] at e
    by_contra! m
    exact (not_lt_of_ge e) (hs.trans_le (le_mul_of_one_le_right zero_le m))
  refine ⟨?_,strict a,strict b⟩
  have W : v ((wOf Y (sectionT Y w)).coeff 1)<1 := strict hl
  rw [(actual_second_H_constant h.center w).2.2.2.1] at W
  have p := v.map_add_lt W (show v (Y.coeff 29)<1 from h.small 29)
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  rwa [sub_add_cancel,map_mul,three,one_mul] at p

omit pole in
theorem low_integral (pivot : v w.b=1 ∨ v w.f=1 ∨ v w.g=1) : v w.s≤1 ∧ v w.r≤1 := by
  by_contra! n
  have u : 1<size v w.s w.r := by
    by_contra! e
    exact (not_le_of_gt (n ((le_max_left _ _).trans e))) ((le_max_right _ _).trans e)
  obtain ⟨b,f,g⟩ := h.forced_small hc ht u
  rcases pivot with q|q|q
  · exact b.ne q
  · exact f.ne q
  · exact g.ne q

#print axioms projected
#print axioms pivots
#print axioms projected_bound
#print axioms forced_small
#print axioms low_integral
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Model
