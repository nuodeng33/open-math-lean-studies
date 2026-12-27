import FirstPeakOcticSeven

/-! Elimination of the fifth projection at both finite and infinite quartic displacement. The rapid quadratic displacement forces the signed seventh projection to be silent. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Octic
open Tenth Direction Dilation PencilTwist
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
open Quartic
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}

theorem fifth_zero (m : Active A Y w o) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation)
    (fast : max 1 (A.valuation w.t)<A.valuation w.s)
    (f : A.valuation w.f<1)
    (g : A.valuation w.g<A.valuation o)
    (p : A.valuation (entry Y w)<A.valuation o)
    (h7 : A.valuation ((pOf Y (sectionT Y w)).coeff 7)<A.valuation o)
    (hj : A.valuation ((lOf Y (sectionT Y w)).coeff 3)<A.valuation o) :
    let T := sectionT Y w
    let P := pOf Y T
    let V := vOf Y T
    red A ((P.coeff 5-P.coeff 8*V.coeff 5)/o)=0 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  intro T P V
  let W := wOf Y T
  let L := lOf Y T
  let O := Y%ₘT
  let v := A.valuation
  let H := W.coeff 2/2
  let D := w.c-H*w.s
  let G := parityGrade v (v o)
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hv : Centered V 8 := v_top h.center ok.cent
  have hw : Centered W 4 := w_top h.center ok.cent
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree≤7 from Nat.le_of_lt_succ (l_bound h.center ok.cent))
      ok.L7 (by decide)
  have gr : Integral v (v o) T V W L P O := graded m h hc
  have rows' : Top T V W L P O w.t w.c w.s w.r := Tenth.top h
  have e5 : L.coeff 5=w.g := ok.L5
  have g' : v (L.coeff 5)<v o := by rw [e5];exact g
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have hn := v.pos_iff.mpr m.nz
  have hh : v H≤1 := by unfold H;rw [map_div₀,two,div_one];exact (gr.w 2).1
  have hk : 2*H=W.coeff 2 := mul_div_cancel₀ _ two_ne_zero
  have hs := (max_lt_iff.mp fast).1
  have ht := (max_lt_iff.mp fast).2
  have sn := v.pos_iff.mp (zero_lt_one.trans hs)
  have fs := fast.trans_le (le_max_left _ (v w.r))
  have c := (larger m h hc fs).2.2.1
  have hr := rows'.r_small gr hn two hs c ht.le p h7
  have u : v (w.t^2/w.s)<1 := by
    rcases le_or_gt (v w.t) 1 with z|z
    · rw [map_div₀,map_pow,div_lt_one₀ (v.pos_iff.mpr sn)]
      exact (pow_le_one₀ zero_le z).trans_lt hs
    have r := fast_slots m h hc z (ht.trans_le (le_max_left _ (v w.r)))
    have t := r.2.1
    rw [(reads.of_lt f).2] at t
    exact (red_vanish r.1).mp (by linear_combination t/3)
  have sw := rows'.l_small gr hn two hs c ht (by
    have a := u.le
    rwa [map_div₀,div_le_one₀ (v.pos_iff.mpr sn)] at a) p h7 g'
  have cen := rows'.center gr m.small (hr.trans m.small).le hs ht u.le hk
  have bd : v D≤1 := by
    have j : v (2*D)≤1 := cen.1
    rwa [map_mul,two,one_mul] at j
  rw [(reads.of_lt u).2,zero_mul,zero_add] at cen
  have sm {x : K} (e : v x<v o) : v (x/o)<1 := by
    rw [map_div₀,div_lt_one₀ hn];exact e
  have sy : v (w.s*W.coeff 1*V.coeff 6/o)<1 := by
    apply sm
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (gr.v0 6).1).trans_lt sw
  let deficit := red A ((P.coeff 5-P.coeff 8*V.coeff 5)/o)
  have done {a : K} (e : reads A (a/o) (-deficit)) (sa : v (a/o)<1) : deficit=0 :=
    neg_eq_zero.mp (e.2.symm.trans (reads.of_lt sa).2)
  rcases le_or_gt (v w.t) 1 with t|t
  · let R := constantPart T V W L P O w.t D w.r
    let S := linearPart T V W L P w.t D w.r H
    have y := separation gr m.nz hr hh cen p h7 (show v (w.t*L.coeff 5)<v o by
      rw [map_mul];exact (mul_le_of_le_one_left zero_le t).trans_lt g')
    have lin : reads A (cut V 7 S/o) (-deficit) := by rw [direct _ _ _ _ hv hw hl];exact y
    apply done lin
    have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
      rw [ok.P9,ok.P11,mul_assoc]
    have cutEq : cut V 7 (Y%ₘsecD Y w)=0 := h.projected _ (by decide)
    have eq := (SecondPole.three_low_slots h.center ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r).2.2.2
    have split := split_remainder T V W L P O (Y%ₘsecD Y w) w.t w.c w.s w.r H eq
    dsimp only at split
    have hT : T=L+V*W := (modByMonic_add_div _ _).symm
    rw [split,cut_sub,cut_add,cut_add,cut_scale,cut_scale,cut_scale,
      cut_axis _ _ (by decide),mul_zero,sub_zero,cut_square _ _ _ _ _ _ _ _ _ hT hv hw hl hk
        7 (by decide),ite_eq_right (by decide),coeff_eq_zero_above hl (by decide : 6<7)] at cutEq
    have r0 := (bounded_parts v (v o) T V W L P O w.t D w.r H
      gr.t gr.v0 gr.w gr.l gr.p gr.o m.small.le t bd hr.le hh).1
    have re : v (cut V 7 R/o)≤1 := by
      rw [map_div₀,div_le_one₀ hn]
      exact (bounded_cut _ _ V R 7 gr.v0 r0).2 (by decide)
    have small : v (cut V 7 R/o/w.s)<1 := by
      rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr sn)]
      exact re.trans_lt hs
    have l : cut V 7 S/o=w.s*W.coeff 1*V.coeff 6/o-cut V 7 R/o/w.s := by
      change cut V 7 R+w.s*cut V 7 S+w.s^2*(0-0-W.coeff 1*V.coeff 6)=0 at cutEq
      field_simp [m.nz]
      linear_combination cutEq
    rw [l]
    exact v.map_sub_lt sy small
  let R := reducedBase T V W L P O w.t w.c w.s w.r
  let S := reducedSlope T V W L P w.t w.c w.s w.r
  let z := w.t⁻¹
  have tn := v.pos_iff.mp (zero_lt_one.trans t)
  have hz : v z<1 := by unfold z;rw [map_inv₀];exact inv_lt_one_of_one_lt₀ t
  have hd : v (z*D)<1 := Six.small_times _ hz bd
  have br : v (z*w.r)<v o := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le hz.le).trans_lt hr
  have rb : G.Good R := (gr.layers m.small.le hz.le hd.le br.le hh).1
  have h1 := fifth_slope gr m.nz hz hd (sm br) hh (br.trans m.small) hl hw
    (sm g') (sm hj) (sm p)
  have h5 := get_fifth gr m.nz t ht hv hw u.le sw.le
    (sm ((larger m h hc fs).2.2.2.2)) (sm hr) rb h1 (fast_equation h tn sn 5 (by decide))
  have tg : v (w.t*L.coeff 5)<v o := by
    have j := Six.small_times _ u h5.1
    rw [show w.t^2/w.s*(L.coeff 5/o/(w.t/w.s))=w.t*L.coeff 5/o by field_simp,
      map_div₀,div_lt_one₀ hn] at j
    exact j
  have y := separation gr m.nz hr hh cen p h7 tg
  have lin : reads A (w.t*cut V 7 S/o) (-deficit) := by
    rw [cut,hv.prev (by decide),mul_zero,sub_zero]
    unfold S reducedSlope
    rw [linear_at _ _ _ _ _ _ _ _ _ 7 (by decide),ite_eq_right (by decide),
      hv.prev (by decide),coeff_eq_zero_above hw.degree.le (by decide : 4<7-1),
      coeff_eq_zero_above hl (by decide : 6<7)]
    change reads A (w.t*(2*(z*D*V.coeff 5+z*w.r*V.coeff 4+H*(z*D)*0+
      H*(z*w.r)*V.coeff 6)-z*(P.coeff 5+H*P.coeff 7)-2*(L.coeff 5+H*0)+
      (z*T.coeff 6+0)*P.coeff 11+0)/o) _
    convert y using 1
    unfold z D H
    field_simp
    ring
  apply done lin
  have j := fast_equation h tn sn 7 (by decide)
  change mainEq V W L P R S H w.r (w.t/w.s) (w.t^2/w.s) 7 at j
  unfold mainEq at j
  rw [ite_eq_right (by decide : (7:ℕ)≠3),sub_zero,ite_eq_right (by decide : (7:ℕ)≠3),
    mul_zero,sub_zero,show W.coeff (7-1)=0 from coeff_eq_zero_above hw.degree.le (by decide),
    mul_zero,sub_zero,coeff_eq_zero_above hl (by decide : 6<7),zero_add,
    (slope_slots hv hw).2.2.2,(axis_slots (V:=V) hw H).2.2.2,mul_zero,mul_zero,
    add_zero,mul_zero,sub_zero] at j
  have id : w.t*cut V 7 S/o=w.s*W.coeff 1*V.coeff 6/o-(w.t^2/w.s)*(cut V 7 R/o) := by
    change W.coeff 1*V.coeff 6=(w.t/w.s)^2*cut V 7 R+w.t/w.s*cut V 7 S at j
    rw [mul_assoc w.s,show W.coeff 1*V.coeff 6=_ from j]
    field_simp
    ring
  have re : v (cut V 7 R/o)≤1 := by
    rw [map_div₀,div_le_one₀ hn]
    exact (bounded_cut _ _ V R 7 gr.v0 rb).2 (by decide)
  rw [id]
  exact v.map_sub_lt sy (Six.small_times _ u re)

#print axioms fifth_zero
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
