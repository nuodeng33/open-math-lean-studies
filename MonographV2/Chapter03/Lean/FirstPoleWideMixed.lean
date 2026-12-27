import FirstPoleWideLayers
import FirstPoleWideCube
import FirstPoleWideShift
import FirstPoleWideGrade
import FirstPoleWideRatio
import FirstPoleWideSlots
import FirstPoleWideSlope
import FirstPoleWideSmall

/-! The sixth pivot and the two odd slots force the actual odd scale to be the target scale when the quadratic shift grows faster than the quartic. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {T V W L P O : K[X]} {t c s r : K}
def mainEq (V W L P R S : K[X]) (h r Z U : K) (i : ℕ) : Prop :=
  (L.coeff i-(if i=3 then P.coeff 11 else 0))+W.coeff 1*V.coeff (i-1) =
    Z^2*(cut V i R-3*r*W.coeff (i-1))+Z*(cut V i S-4*r*(if i=3 then 1 else 0))-
      U*(Z*cut V i (W*W)+3*cut V i (axis h*W))

theorem combine (a b c A B C D t z s : K)
    (hs : s≠0) (e : z*t=1) (q : a+s*b+s^2*(-c)=0)
    (ea : z^2*a=A-t*B) (eb : z*b=C-3*t*D) :
    c=(t/s)^2*A+(t/s)*C-(t^2/s)*((t/s)*B+3*D) := by
  have h1 : t^2*A=a+t^3*B := by
    have e2 : z^2*t^2=1 := by rw [←mul_pow,e,one_pow]
    linear_combination a*e2-t^2*ea
  have h2 : t*C=b+3*t^2*D := by
    linear_combination b*e-t*eb
  field_simp
  linear_combination -q-h1-s*h2

theorem equation (T V W L P O : K[X]) (t z s d r h : K) (e : z*t=1) (hs : s≠0)
    (hT : T=L+V*W) (hv : Centered V 8) (hw : Centered W 4)
    (hL : L.natDegree≤6) (hk : 2*h=W.coeff 2)
    (i : ℕ) (hi : 4 < i ∨ i=3)
    (row : cut V i (constantPart T V W L P O t (t*d) r +
      C s * linearPart T V W L P t (t*d) r h +
      C (s^2)*squarePart T V W P t (t*d) r h-C (s^3)*axis h) = 0) :
    mainEq V W L P (base T V W L P O z d (z*r)) (linear T V W L P z d (z*r) h)
      h r (t/s) (t^2/s) i := by
  rw [cut_sub,cut_add,cut_add,cut_scale,cut_scale,cut_scale,
    cut_axis V i hi h,mul_zero,sub_zero,cut_square _ _ _ _ _ _ _ _ _ hT hv hw hL hk i hi] at row
  let a := cut V i (constantPart T V W L P O t (t*d) r)
  let b := cut V i (linearPart T V W L P t (t*d) r h)
  obtain ⟨A,B⟩ := expansion T V W L P O z t d r h e
  unfold mainEq
  refine combine a b _ _ _ _ _ t z s hs e ?_ ?_ ?_
  · unfold a b
    linear_combination row
  · unfold a
    rw [←cut_scale,A,cut_sub,cut_scale,lower_cube _ _ hw _ _ _ _ e _ hi]
    ring
  unfold b
  rw [←cut_scale,B,cut_sub,cut_scale,lower_square _ _ _ _ _ _ _ e _ hi]
  ring

#print axioms combine
#print axioms equation
end

section
def reducedBase (T V W L P O : K[X]) (t c s r : K) :=
  let h := W.coeff 2/2
  let z := t⁻¹
  base T V W L P O z (z*(c-h*s)) (z*r)

def reducedSlope (T V W L P : K[X]) (t c s r : K) :=
  let h := W.coeff 2/2
  let z := t⁻¹
  linear T V W L P z (z*(c-h*s)) (z*r) h

variable [CharZero K]

theorem actual_equation (x : AffineB.Labels K) (tn : (origInput x).t≠0) (sn : (origInput x).s≠0)
    (i : ℕ) (hi : 4 < i ∨ i=3) :
    let w := origInput x
    let Y := AffineB.F x
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    mainEq V W L P (reducedBase T V W L P (Y%ₘT) w.t w.c w.s w.r)
      (reducedSlope T V W L P w.t w.c w.s w.r) (W.coeff 2/2) w.r (w.t/w.s) (w.t^2/w.s) i := by
  intro w Y T V W L P
  let h := W.coeff 2/2
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have d : T=L+V*W := (modByMonic_add_div _ _).symm
  have l : L.natDegree≤6 := by
    have l7 : L.natDegree≤7 := Nat.le_of_lt_succ
      (rem_bound (v_top hy ok.cent).monic (v_top hy ok.cent).degree (by decide))
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases q : j=7
    · subst j;exact ok.L7
    exact coeff_eq_zero_above l7 (by omega)
  apply equation T V W L P (Y%ₘT) w.t w.t⁻¹ w.s (w.t⁻¹*(w.c-h*w.s)) w.r h
    (inv_mul_cancel₀ tn) sn d (v_top hy ok.cent) (w_top hy ok.cent) l
    (mul_div_cancel₀ _ two_ne_zero) i hi
  rw [mul_inv_cancel_left₀ tn]
  have raw : cut V i (Y%ₘAffineB.twelfth x)=0 := cut_original x i hi
  rw [actual_split x h] at raw
  exact raw

variable [Algebra PencilField K] {A : ValuationSubring K}

theorem actual_layers (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (fast : A.valuation (origInput x.val).t <
      size A.valuation (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let g := parityGrade A.valuation (oddScale A.valuation x)
    g.Good (reducedBase T V W L P (Y%ₘT) w.t w.c w.s w.r) ∧
      g.Good (reducedSlope T V W L P w.t w.c w.s w.r) := by
  intro w Y T V W L P g
  obtain ⟨_,hr,_,_,h,d⟩ := larger_shift hc x ht pole fast
  have z : A.valuation w.t⁻¹≤1 := by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ pole).le
  refine (bounded_section hc x ht).layers (scaled_divisions hc x ht).1 z d ?_ h
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le z).trans hr

#print axioms actual_equation
#print axioms actual_layers
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
theorem sixth (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (fast : A.valuation (origInput x.val).t <
      size A.valuation (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let L := lOf Y T
    let W := wOf Y T
    let U := w.t^2/w.s
    A.valuation U≤1 ∧ red A (L.coeff 6)= -3*red A U ∧
      A.valuation (w.s*W.coeff 1)≤oddScale A.valuation x := by
  let : CharZero (ResidueField A) := residual_charZero hc
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let R := reducedBase T V W L P (Y%ₘT) w.t w.c w.s w.r
  let S := reducedSlope T V W L P w.t w.c w.s w.r
  let Z := w.t/w.s
  let U := w.t^2/w.s
  let h := W.coeff 2/2
  let g := parityGrade A.valuation (oddScale A.valuation x)
  have a : Integral A.valuation (oddScale A.valuation x) T V W L P (Y%ₘT) := bounded_section hc x ht
  have hw : Centered W 4 := w_top (AffineB.F_top _) (section_center _ _)
  obtain ⟨hs,_,c,wl,_,_⟩ := larger_shift hc x ht pole fast
  have tn : w.t≠0 := A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans pole))
  have sp := zero_lt_one.trans (pole.trans hs)
  have sn : w.s≠0 := A.valuation.ne_zero_iff.mp sp.ne'
  have hZ : A.valuation Z<1 := by unfold Z;rw [map_div₀];exact (div_lt_one₀ sp).mpr hs
  have hu := (scaled_divisions hc x ht).1
  obtain ⟨rb,sb⟩ := actual_layers hc x ht pole fast
  have e : mainEq V W L P R S h w.r Z U 6 := actual_equation x.val tn sn 6 (by decide)
  unfold mainEq at e
  rw [ite_eq_right (by decide : (6:ℕ)≠3),sub_zero,ite_eq_right (by decide : (6:ℕ)≠3),mul_zero,sub_zero,
    show W.coeff (6-1)=0 from coeff_eq_zero_above hw.degree.le (by decide),
    mul_zero,sub_zero,(axis_slots (V:=V) hw h).1,mul_one] at e
  have y : A.valuation (W.coeff 1*V.coeff (6-1))<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (a.v0 _).1).trans_lt (wl.trans_le hu)
  have j : g.Good (W*W) := g.good_mul a.w a.w
  have r : A.valuation (cut V 6 R)≤1 := (bounded_cut _ _ V R 6 a.v0 rb).1
  have s : A.valuation (cut V 6 S)≤1 := (bounded_cut _ _ V S 6 a.v0 sb).1
  have k : A.valuation (cut V 6 (W*W))≤1 := (bounded_cut _ _ V (W*W) 6 a.v0 j).1
  obtain ⟨bound,eq⟩ := base_pivot (reads.of_le (a.l 6).1) y r s k hZ e
  have b : A.valuation (w.t^2)≤A.valuation w.s := by
    change A.valuation (w.t^2/w.s)≤1 at bound
    rw [map_div₀] at bound
    exact (div_le_one₀ sp).mp bound
  have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
  exact ⟨bound,eq,(original_top x.val).1.better_slope a two (pole.trans hs) c hs.le b⟩

#print axioms sixth
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
theorem small_actual (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (fast : A.valuation (origInput x.val).t <
      size A.valuation (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let L := lOf Y T
    let P := pOf Y T
    let u := oddScale A.valuation x
    A.valuation (L.coeff 5)<u ∧ A.valuation (L.coeff 3-P.coeff 11)<u := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let R := reducedBase T V W L P (Y%ₘT) w.t w.c w.s w.r
  let S := reducedSlope T V W L P w.t w.c w.s w.r
  let Z := w.t/w.s
  let U := w.t^2/w.s
  let h := W.coeff 2/2
  have a : Integral A.valuation (oddScale A.valuation x) T V W L P (Y%ₘT) := bounded_section hc x ht
  have hw : Centered W 4 := w_top (AffineB.F_top _) (section_center _ _)
  obtain ⟨hs,hr,_,wl,_,_⟩ := larger_shift hc x ht pole fast
  have tn : w.t≠0 := A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans pole))
  have sp := zero_lt_one.trans (pole.trans hs)
  have sn : w.s≠0 := A.valuation.ne_zero_iff.mp sp.ne'
  have hZ : A.valuation Z<1 := by unfold Z;rw [map_div₀];exact (div_lt_one₀ sp).mpr hs
  obtain ⟨rb,sb⟩ := actual_layers hc x ht pole fast
  have three : A.valuation 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have four : A.valuation 4=1 := by simpa using hc.integer_unit 4 (by decide)
  have k (i : ℕ) (hi : i=5 ∨ i=3) :
      A.valuation (L.coeff i-(if i=3 then P.coeff 11 else 0))<oddScale A.valuation x := by
    have eq : mainEq V W L P R S h w.r Z U i := actual_equation x.val tn sn i (by omega)
    exact small_pair (h:=h) (oddScale_pos _ _) hZ (sixth hc x ht pole fast).1 hw three four hr
      wl a.v0 a.w rb sb hi eq
  have b := k 5 (by decide)
  rw [ite_eq_right (by decide : (5:ℕ)≠3),sub_zero] at b
  exact ⟨b,k 3 (by decide)⟩

theorem odd_target (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (fast : A.valuation (origInput x.val).t <
      size A.valuation (origInput x.val).s (origInput x.val).r) :
    oddScale A.valuation x = A.valuation (parameter K) := by
  let v := A.valuation
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let u := oddScale A.valuation x
  have htau : v (parameter K)≤u := (le_max_left _ _).trans (le_max_left _ _)
  refine le_antisymm ?_ htau
  by_contra! small
  have hu := oddScale_pos v x
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have hY : Y%ₘT+T*P+T*T*V=Y := v_decompose Y T
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have hV : Centered V 8 := v_top hy ok.cent
  have hW : Centered W 4 := w_top hy ok.cent
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have hP : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ok.cent)
  have hO : (Y%ₘT).natDegree ≤11 :=
    Nat.le_of_lt_succ (rem_bound ok.cent.monic ok.cent.degree (by decide))
  obtain ⟨bg',bj⟩ := small_actual hc x ht pole fast
  have hw := (larger_shift hc x ht pole fast).2.2.2.1
  obtain ⟨_,t0,v0,p0,w0,_,_⟩ := scaled_divisions hc x ht
  have hy' (j : ℕ) (hj : j%2=1) : v (Y.coeff j)<u :=
    ((target_grade v (v (parameter K)) hc x le_rfl j).2 hj).trans_lt small
  have bg : v w.g<u := by rw [←ok.L5];exact bg'
  obtain ⟨a,b⟩ := reverse_nine hu three T V W L P (Y%ₘT) Y hT hY ok.cent hV hW
    hL hP hO t0 v0 w0 p0 hy' hw bg' bj
  rw [ok.b] at a
  have q : oddScale v x < u := max_lt (max_lt small a) (max_lt bg b)
  exact (lt_irrefl u) q

theorem directions (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (fast : A.valuation (origInput x.val).t <
      size A.valuation (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let R := shiftR3 (Y/ₘT) V U
    let τ := parameter K
    let v := view A τ V
    let k := view A τ W 2
    reads A (U.coeff 2) (v 6-k) ∧ reads A (U.coeff 1/τ) (v 5) ∧
    reads A (R.coeff 6) (v 6-2*k) ∧ reads A (R.coeff 5/τ) (v 5) ∧
    reads A (R.coeff 3/τ) (2*(v 6-k)*v 5-v 3) ∧
    reads A (Y.coeff 29/τ) (3*v 5) := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let τ := parameter K
  let R := shiftR3 Q V U
  let v := view A τ V
  let k := view A τ W 2
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have sc := scaled_divisions hc x ht
  have e := odd_target hc x ht pole fast
  rw [e] at sc
  obtain ⟨_,_,v0,_,w0,_,_⟩ := sc
  have ll : reads A (W.coeff 1/τ) 0 := by
    apply reads.of_lt
    rw [map_div₀]
    exact (div_lt_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn))).mpr
      ((larger_shift hc x ht pole fast).2.2.2.1.trans_eq e)
  have bb : reads A (V.coeff 5/τ) (v 5) := reads.odd hn v0 (by decide)
  have aa : reads A (V.coeff 6) (v 6) := reads.even v0 (by decide)
  have kk : reads A (W.coeff 2) k := reads.even w0 (by decide)
  have cc : reads A (V.coeff 3/τ) (v 3) := reads.odd hn v0 (by decide)
  obtain ⟨r6,r5,r3,u2,u1,y29⟩ := top_three hy ok.cent
  change U.coeff 2=V.coeff 6-W.coeff 2 at u2
  change U.coeff 1=V.coeff 5-W.coeff 1 at u1
  change R.coeff 6=V.coeff 6-2*W.coeff 2 at r6
  change R.coeff 5=V.coeff 5-2*W.coeff 1 at r5
  change R.coeff 3=2*U.coeff 1*U.coeff 2-V.coeff 3 at r3
  change Y.coeff 29=3*V.coeff 5+2*W.coeff 1 at y29
  have ku : reads A (U.coeff 2) (v 6-k) := u2.symm ▸ aa.sub kk
  have bu : reads A (U.coeff 1/τ) (v 5) := by
    rw [u1,sub_div]
    simpa only [sub_zero] using bb.sub ll
  refine ⟨ku,bu,?_,?_,?_,?_⟩
  · exact r6.symm ▸ aa.sub kk.twice
  · change reads A (R.coeff 5/τ) (v 5)
    rw [r5,sub_div,mul_div_assoc]
    simpa only [mul_zero,sub_zero] using bb.sub ll.twice
  · change reads A (R.coeff 3/τ) (2*(v 6-k)*v 5-v 3)
    rw [r3,show (2*U.coeff 1*U.coeff 2-V.coeff 3)/τ =
          2*U.coeff 2*(U.coeff 1/τ)-V.coeff 3/τ by ring]
    exact (ku.twice.mul bu).sub cc
  change reads A (Y.coeff 29/τ) (3*v 5)
  rw [y29,show (3*V.coeff 5+2*W.coeff 1)/τ =
    2*(V.coeff 5/τ)+V.coeff 5/τ+2*(W.coeff 1/τ) by ring,
    show 3*v 5=2*v 5+v 5+2*0 by ring]
  exact (bb.twice.add bb).add ll.twice

theorem nonzero_fifth [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t)
    (fast : A.valuation (origInput x.val).t <
      size A.valuation (origInput x.val).s (origInput x.val).r) :
    view A (parameter K) (secV (AffineB.F x.val) (origInput x.val)) 5 ≠ 0 := by
  obtain ⟨_,_,_,_,_,y⟩ := directions hc x ht pole fast
  have u := y.2
  have q := target_readout A x 29
  change layer A (parameter K) 29 ((AffineB.F x.val).coeff 29)=red A (constants K 29) at q
  rw [layer_odd _ _ (by decide)] at q
  intro hh
  change view A (parameter K) (vOf (AffineB.F x.val)
    (sectionT (AffineB.F x.val) (origInput x.val))) 5=0 at hh
  apply (residual_labels hc).ne_zero 29
  exact q.symm.trans (u.trans (by rw [hh,mul_zero]))

#print axioms small_actual
#print axioms odd_target
#print axioms directions
#print axioms nonzero_fifth
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
