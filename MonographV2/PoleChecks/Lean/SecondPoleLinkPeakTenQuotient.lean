import SecondPoleLinkPeakTenRows
import SecondPoleLinkPeakPolarCubic
import SecondPoleLinkPeakReciprocal
import FirstPeakTenthQuotient
import SecondPoleLinkPeakTenTransport

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

section
variable {R : Type} [CommRing R]

theorem ten_graded_shift (g : Grade R) {s r : R} {U : R[X]}
    (hs : g.pure 2 s) (hr : g.pure 1 r) (hu : g.Good U)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    g.pure j (PolarFinite.shiftLin s r U j) := by
  rcases hj with rfl|rfl|rfl
  · rw [PolarFinite.shiftLin,ite_eq_left rfl]
    exact g.period (by decide) hs
  · rw [PolarFinite.shiftLin,ite_eq_right (by decide),ite_eq_left rfl]
    exact g.period (by decide) hr
  rw [PolarFinite.shiftLin,ite_eq_right (by decide),ite_eq_right (by decide)]
  exact g.add (g.mul hs (hu 1)) (g.mul hr (hu 2))



theorem ten_wbar (g : Grade R) {V W : R[X]} (hV : g.Good V) (hW : g.Good W) :
    g.Good (wbar V W) := by
    have h2 : g.pure 2 (V.coeff 6-W.coeff 2) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 6)) (g.neg (hW 2))
    have h1 : g.pure 1 (V.coeff 5-W.coeff 1) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 5)) (g.neg (hW 1))
    exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
      (by simpa only [pow_one] using g.mono h1)

variable [Nontrivial R]

theorem ten_top_three {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let R := shiftR3 Q V U
    R.coeff 6=V.coeff 6-2*W.coeff 2 ∧
    R.coeff 5=V.coeff 5-2*W.coeff 1 ∧
    R.coeff 3=2*U.coeff 1*U.coeff 2-V.coeff 3 ∧
    U.coeff 2=V.coeff 6-W.coeff 2 ∧ U.coeff 1=V.coeff 5-W.coeff 1 ∧
    Y.coeff 29=3*V.coeff 5+2*W.coeff 1 := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  have hQ : Centered Q 20 := div_centered hy ht (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have q := finite_centered_div_offset23 hy ht (by decide) (by decide)
  have v := finite_centered_div_offset23 hQ ht (by decide) (by decide)
  have w := finite_centered_div_offset23 ht hv (by decide) (by decide)
  change Q.coeff 18=Y.coeff 30-T.coeff 10 ∧ Q.coeff 17=Y.coeff 29-T.coeff 9 at q
  change V.coeff 6=Q.coeff 18-T.coeff 10 ∧ V.coeff 5=Q.coeff 17-T.coeff 9 at v
  change W.coeff 2=T.coeff 10-V.coeff 6 ∧ W.coeff 1=T.coeff 9-V.coeff 5 at w
  have u2 : U.coeff 2=V.coeff 6-W.coeff 2 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have u1 : U.coeff 1=V.coeff 5-W.coeff 1 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have h := second_finite_reciprocal_leading hQ hv hu (T.coeff 10) (T.coeff 9) (Y.coeff 30)
    (Y.coeff 29) q.1 q.2 (by rw [v.1,q.1];ring) (by rw [v.2,q.2];ring)
    (by rw [u2,w.1,v.1,q.1];ring) (by rw [u1,w.2,v.2,q.2];ring)
  dsimp only
  refine ⟨?_,?_,h.2.2,u2,u1,?_⟩
  · rw [h.1,w.1,v.1,q.1]
    ring
  · rw [h.2.1,w.2,v.2,q.2]
    ring
  rw [w.2,v.2,q.2]
  ring


end

def tenPick (i : ℕ) (x : DualNumber K) := if i=6 then x.fst else x.snd

omit [CharZero K] in
theorem ten_pick_bounded {i : ℕ} (hi : i=6 ∨ i=5 ∨ i=3) {x : DualNumber K}
    (hx : (secondFiniteValGrade A.valuation 1 1 le_rfl).pure i x) :
    A.valuation (tenPick i x)≤1 := by
  rcases hi with rfl|rfl|rfl
  · exact hx.2
  · exact hx.2
  exact hx.2.trans (one_mul _).le

omit [CharZero K] in
theorem ten_pick_read (i : ℕ) (x u a b r f g m : DualNumber K)
    (hx : x.snd=0) (hu : u.snd=0)
    (h : 0=r+x*f+x^2*g+x^3*a+b*u-x*m) :
    0=tenPick i r+x.fst*tenPick i f+x.fst^2*tenPick i g+x.fst^3*tenPick i a+
      tenPick i b*u.fst-x.fst*tenPick i m := by
  unfold tenPick
  split
  · simpa only [TrivSqZeroExt.fst_zero,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow] using congrArg TrivSqZeroExt.fst h
  have e := congrArg TrivSqZeroExt.snd h
  simp only [pow_succ,pow_zero,one_mul,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_zero,TrivSqZeroExt.fst_mul,
    show ∀ u z : DualNumber K, (u*z).snd=u.fst*z.snd+u.snd*z.fst from fun _ _ => rfl,
    hx,hu,zero_mul,mul_zero,zero_add,add_zero] at e
  linear_combination e

variable [Algebra PencilField K]

theorem PeakData.ten_line (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (hs : A.valuation w.s.fst≤1) (hr : A.valuation w.r.snd≤1)
    (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
    let Y := NormalB.target y
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    let P := pOf Y T
    let L := lOf Y T
    Line A.valuation w.x.fst w.u.fst (tenPick i ((shiftR3 Q V U).coeff i))
      (tenPick i (L.coeff i-(if i=3 then P.coeff 11 else 0))) := by
  let Y := NormalB.target y
  let T := sectionT Y w
  let V := vOf Y T
  let P := pOf Y T
  let g := secondFiniteValGrade A.valuation 1 1 le_rfl
  have hy : Centered Y 32 := NormalB.target_top _
  have t : Centered T 12 := section_center _ _
  obtain ⟨ht,_,hv,hp,hw,hl⟩ := h.ten_grade hc
  obtain ⟨_,_,_,_,_,hx,_,hu,_,s,r⟩ := h.pure
  obtain ⟨c₀,c₁,c₂⟩ := pure_reciprocal_pair g hy t h.target_grade ht hv hw
  have c₃ := peak_reciprocal_last g hy t h.target_grade ht hv hw
  have sh := ten_graded_shift g (s:=w.s) (r:=w.r) ⟨s,hs⟩ ⟨r,hr⟩ (ten_wbar g hv hw) i hi
  have pr : g.pure i (if i=3 then P.coeff 11 else 0) := by
    split
    · exact g.period (by omega) (hp 11)
    exact g.zero i
  have b := g.add (hl i) (g.neg pr)
  rw [←sub_eq_add_neg] at b
  refine make_line _ (ten_pick_bounded hi (c₃ i)) (ten_pick_bounded hi b)
    (ten_pick_bounded hi (c₀ i)) (ten_pick_bounded hi (c₁ i))
    (ten_pick_bounded hi (c₂ i)) (ten_pick_bounded hi sh) ?_
  exact ten_pick_read i _ _ _ _ _ _ _ _ hx hu (PolarFinite.cubic_row hy w h.solve i hi)

#print axioms ten_graded_shift
#print axioms ten_wbar
#print axioms ten_top_three
#print axioms tenPick
#print axioms ten_pick_bounded
#print axioms ten_pick_read
#print axioms PeakData.ten_line
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

theorem PeakData.ten_columns [Algebra PencilField K]
    (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (hs : A.valuation w.s.fst≤1) (hr : A.valuation w.r.snd≤1) :
    let Y := NormalB.target y
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let c := (V.coeff 6).fst-2*(W.coeff 2).fst
    let l := (V.coeff 5).snd-2*(W.coeff 1).snd
    let H := (hOf Y T).snd
    let J := (peakDivision Y w).J.snd
    let p := peakParam y w
    Line A.valuation w.x.fst w.u.fst c w.f.fst ∧
    Line A.valuation w.x.fst w.u.fst l w.g.snd ∧
    Line A.valuation w.x.fst w.u.fst (2*c*l-H) (J-p) := by
  let Y := NormalB.target y
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let c := (V.coeff 6).fst-2*(W.coeff 2).fst
  let l := (V.coeff 5).snd-2*(W.coeff 1).snd
  let H := (hOf Y T).snd
  let J := (peakDivision Y w).J.snd
  let p := peakParam y w
  have top : Centered Y 32 := NormalB.target_top y
  obtain ⟨a,b,d,e,f,_⟩ := ten_top_three top (section_center Y w)
  have even := h.ten_line hc hs hr 6 (by decide)
  have fifth := h.ten_line hc hs hr 5 (by decide)
  have third := h.ten_line hc hs hr 3 (by decide)
  dsimp only at even fifth third
  rw [a,ite_eq_right (by decide),sub_zero,(sectionT_ok top w).L6] at even
  rw [b,ite_eq_right (by decide),sub_zero,(sectionT_ok top w).L5] at fifth
  rw [d,e,f,ite_eq_left rfl,←peak_forced_entry top] at third
  have h₆ : Line A.valuation w.x.fst w.u.fst c w.f.fst := even
  have h₅ : Line A.valuation w.x.fst w.u.fst l w.g.snd := by
    have eq : tenPick 5 (V.coeff 5-2*W.coeff 1)=l := by
      change (V.coeff 5).snd-(2*(W.coeff 1).snd+0*(W.coeff 1).fst)=_
      rw [zero_mul,add_zero]
    rw [eq] at fifth
    exact fifth
  obtain ⟨_,_,hv,_,hw,_⟩ := h.ten_grade hc
  have x : (W.coeff 1).fst=0 := (hw 1).1
  have m : (W.coeff 2).snd=0 := (hw 2).1
  have z : (V.coeff 6).snd=0 := (hv 6).1
  let A₃ := 2*(V.coeff 5-W.coeff 1)*(V.coeff 6-W.coeff 2)-V.coeff 3
  change Line _ _ _ A₃.snd ((L.coeff 3).snd-p) at third
  have u := Tenth.subtract (Tenth.subtract third h₅ (hw 2).2) h₆ (hw 1).2
  have left : A₃.snd-(W.coeff 2).fst*l-(W.coeff 1).snd*c=2*c*l-H := by
    dsimp only [A₃,c,l,H,hOf]
    change (2*((V.coeff 5).fst-(W.coeff 1).fst))*((V.coeff 6).snd-(W.coeff 2).snd)+
      (2*((V.coeff 5).snd-(W.coeff 1).snd)+0*((V.coeff 5).fst-(W.coeff 1).fst))*
      ((V.coeff 6).fst-(W.coeff 2).fst)-(V.coeff 3).snd-
      (W.coeff 2).fst*((V.coeff 5).snd-2*(W.coeff 1).snd)-
      (W.coeff 1).snd*((V.coeff 6).fst-2*(W.coeff 2).fst)=
      2*((V.coeff 6).fst-2*(W.coeff 2).fst)*((V.coeff 5).snd-2*(W.coeff 1).snd)-
      ((V.coeff 3).snd-((V.coeff 6).fst*(W.coeff 1).snd+(V.coeff 6).snd*(W.coeff 1).fst)-
      ((V.coeff 5).fst*(W.coeff 2).snd+(V.coeff 5).snd*(W.coeff 2).fst)+
      (2*(W.coeff 2).fst*(W.coeff 1).snd+
        (2*(W.coeff 2).snd+0*(W.coeff 2).fst)*(W.coeff 1).fst))
    rw [z,m,x]
    ring
  have right : (L.coeff 3).snd-p-(W.coeff 2).fst*w.g.snd-
      (W.coeff 1).snd*w.f.fst=J-p := by
    change _=(L.coeff 3).snd-((W.coeff 2).fst*w.g.snd+(W.coeff 2).snd*w.g.fst)-
      ((W.coeff 1).fst*w.f.snd+(W.coeff 1).snd*w.f.fst)-p
    rw [x,m]
    ring
  refine ⟨h₆,h₅,?_⟩
  change Line _ _ _ (2*c*l-H) (J-p)
  rw [←left,←right]
  exact u

#print axioms PeakData.ten_columns
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K] [CharZero (ResidueField A)]

theorem PeakData.ten_alpha (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) (hs : A.valuation w.s.fst≤1) (hr : A.valuation w.r.snd≤1) :
    A.valuation w.x.fst≤1 := by
  let v := A.valuation
  let Y := NormalB.target y
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let c := (V.coeff 6).fst-2*(W.coeff 2).fst
  let l := (V.coeff 5).snd-2*(W.coeff 1).snd
  let u := red A (y 29).snd
  let b := red A w.b.snd
  let p := red A (peakParam y w)
  let j := Tenth.J 1 u b (red A w.d.fst) p
  by_contra! x
  obtain ⟨j0,l0⟩ := (h.ten_profile hc ha).2 x
  have ell : 3*u-8*b=0 := (mul_eq_zero.mp l0).resolve_left (by norm_num)
  have top : Centered Y 32 := NormalB.target_top y
  obtain ⟨v6,v5,w2,w1,_⟩ := actual_second_H_constant top w
  have ce : c=3*(y 30).fst-8 := by
    unfold c
    rw [v6,w2,show Y.coeff 30=y 30 from peak_target_coeff y 30]
    change (y 30).fst-2*w.a.fst-2*(3*w.a.fst-(y 30).fst)=_
    rw [ha]
    ring
  have le : l=3*(y 29).snd-8*w.b.snd := by
    unfold l
    rw [v5,w1,show Y.coeff 29=y 29 from peak_target_coeff y 29]
    change (y 29).snd-(2*w.b.snd+0*w.b.fst)-2*(3*w.b.snd+0*w.b.fst-(y 29).snd)=_
    ring
  have small : v l<1 := by
    have u0 := reads.of_le h.second
    have b0 := reads.of_le h.b
    have e := (u0.twice.add u0).sub b0.twice.twice.twice
    rw [show 2*(y 29).snd+(y 29).snd-2*(2*(2*w.b.snd))=l by rw [le];ring] at e
    apply (red_vanish e.1).mp
    rw [e.2]
    change 2*u+u-2*(2*(2*b))=0
    linear_combination ell
  have unit : v c=1 := by
    have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
    have eight : v 8=1 := by simpa using hc.integer_unit 8 (by decide)
    have k0 : v (3*(y 30).fst)<1 := by rw [map_mul,three,one_mul];exact h.first 30
    rw [ce]
    apply (v.map_sub_le k0.le eight.le).eq_of_not_lt
    intro f
    have t := v.map_sub_lt k0 f
    rw [sub_sub_cancel,eight] at t
    exact lt_irrefl _ t
  have zu : v (hOf Y T).snd<1 := by
    have eq : peakParam y w=w.x.fst*(hOf Y T).snd := by
      change w.x.fst*(hOf Y T).snd+w.x.snd*(hOf Y T).fst=_
      rw [h.pure.2.2.2.2.2.1,zero_mul,add_zero]
    have q := h.ten_param hc
    rw [eq,map_mul] at q
    by_contra! t
    exact q.not_gt (x.trans_le (le_mul_of_one_le_right zero_le t))
  obtain ⟨i6,i5,i3⟩ := h.ten_columns hc hs hr
  have g : red A w.g.snd=0 := (red_vanish h.g).mpr (Tenth.test i6 i5 unit small x)
  have k3 : v (2*c*l-(hOf Y T).snd)<1 := by
    apply v.map_sub_lt _ zu
    have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
    rw [map_mul,map_mul,two,unit,one_mul,one_mul]
    exact small
  have strict := Tenth.test i6 i3 unit k3 x
  have t := h.ten_read_j hc
  dsimp only at t
  rw [ha,red_one] at t
  have eq : j=p := t.2.symm.trans ((red_congr t.1 (h.ten_param hc)).mpr strict)
  exact Tenth.nontrivial (h.ten_head hc ha) ell g (eq.symm.trans j0) j0

theorem PeakData.ten_quotient (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) (sg : Tenth.Signs (red A w.d.fst) (red A w.x.fst))
    (hs : A.valuation w.s.fst≤1) (hr : A.valuation w.r.snd≤1) :
    A.valuation w.x.fst≤1 ∧ A.valuation w.u.fst≤1 := by
  have x := h.ten_alpha hc ha hs hr
  refine ⟨x,?_⟩
  by_contra! v
  obtain ⟨_,i5,i3⟩ := h.ten_columns hc hs hr
  have g : red A w.g.snd=0 := (red_vanish h.g).mpr (i5.slope_small x v)
  have e := (h.ten_profile hc ha).1 x
  have t := h.ten_read_j hc
  dsimp only at t
  rw [ha,red_one] at t
  have j := t.2.symm.trans ((red_congr t.1 (h.ten_param hc)).mpr (i3.slope_small x v))
  exact Tenth.large_quotient (h.ten_head hc ha) _ sg.2.2 g
    (by linear_combination e.2) j e.1

#print axioms PeakData.ten_alpha
#print axioms PeakData.ten_quotient
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
