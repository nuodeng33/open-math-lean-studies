import SecondPoleLinkShiftTCoeff
import SecondPoleLinkPeakScaledRows
import SecondPoleLinkPeakReciprocal
import SecondOriginalCubicBounds

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1200000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- The leading sixth coefficient is a unit. Absorb the now bounded
odd translation in the lower coefficients before applying the original
weighted inequalities. This does not require s r to be bounded by t. -/
theorem peak_r_tiny (t s c r O J e W : K) (ht : 1<v t) (hs : v s=v t^2)
    (hc : v c≤v s) (h2 : v 2=1) (ho : v O≤1) (hj : v J≤1) (he : v e<1) (hw : v W≤1)
    (h : 0=O-t*J+s*e*W-c*e+2*s*r) : v r<1 := by
  have lt : v t<v s := by rw [hs,pow_two];exact lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht
  have p := zero_lt_one.trans (ht.trans lt)
  have se : v s*v e<v s := mul_lt_of_lt_one_right p he
  have a : v (2*s*r)<v s := by
    rw [show 2*s*r=c*e-(O-t*J+s*e*W) by linear_combination -h]
    apply v.map_sub_lt
    · rw [map_mul];exact (mul_le_mul_of_nonneg_right hc zero_le).trans_lt se
    apply v.map_add_lt
    · exact v.map_sub_lt (ho.trans_lt (ht.trans lt))
        (by rw [map_mul];exact (mul_le_of_le_one_right zero_le hj).trans_lt lt)
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le hw).trans_lt se
  rw [map_mul,map_mul,h2,one_mul] at a
  exact (mul_lt_mul_iff_right₀ p).mp (a.trans_eq (mul_one _).symm)

theorem peak_w_tiny (t s c r g O L D W P S H : K) (ht : 1<v t) (hs : v s=v t^2)
    (hc : v c≤v s) (h2 : v 2=1) (hr : v r≤1) (hg : v g≤1)
    (ho : v O≤1) (hl : v L≤1) (hd : v D≤1) (hh : v H≤1) (hp : v P≤1) (hv : v S≤1)
    (h : 2*c*r-t^2*g=c*H-O-t*L+s*D+s^2*W+r*(P-2*S*s)) : v W<1 := by
  have sr : v (2*S*r)≤1 := by
    rw [map_mul,map_mul,h2,one_mul]
    exact (mul_le_of_le_one_right zero_le hr).trans hv
  have hH : v (H-2*r)≤1 := v.map_sub_le hh (by rwa [map_mul,h2,one_mul])
  have hO : v (O-r*P)≤1 := v.map_sub_le ho (by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hp).trans hr)
  have k := disp_b_bound v t c s 0 g (O-r*P) L (D-2*S*r) W P S (H-2*r) (v t) 1
    le_rfl ht.le (hc.trans_eq hs) h2 (by rw [mul_one,hs]) (by rw [map_zero,mul_zero];exact zero_le)
    le_rfl (by rw [map_zero];exact zero_le) hg hO hl (v.map_sub_le hd sr) hH hp hv
    (by linear_combination h)
  have l : 1<v s := by rw [hs];exact one_lt_pow₀ ht (by decide)
  apply (mul_lt_mul_iff_right₀ (pow_pos (zero_lt_one.trans l) 2)).mp
  rw [mul_one]
  apply k.trans_lt
  rw [←hs,pow_two]
  exact lt_mul_of_one_lt_right (zero_lt_one.trans l) l

theorem peak_fifth (t s c r g O L D N Cc U V Xs Xr Z : K)
    (ht : 1<v t) (hs : v s=v t^2) (hc : v c≤v s) (h2 : v 2=1) (h3 : v 3=1)
    (hr : v r≤1) (hg : v g≤1)
    (ho : v O≤1) (hl : v L≤1) (hd : v D≤1) (hn : v N≤1)
    (he : v Cc≤1) (hu : v U≤1) (hv : v V≤1) (hx : v Xs≤1) (hy : v Xr≤1)
    (hz : v Z≤1)
    (h : 0=O+t*L+t^2*D+t^3*N+c*Cc-2*c*t*g+s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z-s^2*g-3*t^2*r) :
    v s^2*v g≤v t^3 ∧ v g<1 ∧
    ∀ f : K, v f=1 → v (Xs-2*N*f)<1 → v (t^3*N+2*s*t*N*f-s^2*g)<v t^3 := by
  have small {z : K} (e : v z≤1) : v (r*z)≤1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le e).trans hr
  have hO := v.map_add_le ho (small hv)
  have hL := v.map_add_le hl (small hy)
  have hD := v.map_sub_le hd (show v (3*r)≤1 by rwa [map_mul,h3,one_mul])
  have hU := v.map_add_le hu (small hz)
  have z : v 0≤1 := by rw [map_zero];exact zero_le
  have a : 0=O+r*V+t*(L+r*Xr)+t^2*(D-3*r)+t^3*N+c*Cc-2*c*t*g+
      s*(U+r*Z+t*Xs)+0*(V+t*Xr)+s*0*Z-s^2*g-3*t^2*0 := by linear_combination h
  have q := disp_g_bound v t c s 0 g (O+r*V) (L+r*Xr) (D-3*r) N Cc (U+r*Z) V Xs Xr Z
    (v t) 1 le_rfl ht.le (hc.trans_eq hs) h2 h3 (by rw [mul_one,hs])
    (by rw [map_zero,mul_zero];exact zero_le) le_rfl z hg hO hL hD hn he hU hv hx hy hz a
  have gt : v g<1 := by
    apply (mul_lt_mul_iff_right₀ (pow_pos (show 0<v s by rw [hs];exact pow_pos (zero_lt_one.trans ht) _) 2)).mp
    rw [mul_one]
    apply q.trans_lt
    rw [hs,←pow_mul]
    exact pow_lt_pow_right₀ ht (by decide)
  refine ⟨q,gt,?_⟩
  intro f hf hX
  exact disp_pole_five v t c s 0 f g N (O+r*V) (L+r*Xr) (D-3*r) Cc (U+r*Z) V Xs Xr Z
    h2 h3 ht (by rw [hf,mul_one,hs]) (hc.trans_eq hs)
    (by rw [map_zero,mul_zero];exact zero_le) hf.le z gt hO hL hD he (hU.trans_eq hf.symm)
    hv (hX.trans_eq hf.symm) hy hz a

theorem peak_seven (t c s r f g n O L D Cc U V Xr Z : K)
    (ht : 1<v t) (hs : v s=v t^2) (hf : v f=1)
    (hc : v c≤v s) (hr : v r<1)
    (ho : v O≤1) (hl : v L≤1) (hd : v (D-n*f)<1) (he : v Cc<1)
    (hu : v U<1) (hv : v V≤1) (hy : v Xr≤1) (hz : v Z≤1)
    (h : 0=O+t*L+t^2*D+c*Cc+s*(U+t*(-2*g))+r*(V+t*Xr)+s*r*Z) :
    v (t^2*n*f-2*s*t*g)<v t^2*v f := by
  have small {z : K} (e : v z≤1) : v (r*z)<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le e).trans_lt hr
  have hO := v.map_add_le ho (small hv).le
  have hL := v.map_add_le hl (small hy).le
  have hU := v.map_add_lt hu (small hz)
  exact disp_pole_seven v t c s 0 f g n (O+r*V) (L+r*Xr) D Cc (U+r*Z) V Xr Z
    ht (by rw [hf,mul_one,hs]) (hc.trans_eq hs) (by rw [map_zero,mul_zero];exact zero_le)
    (by rw [map_zero];exact zero_le) (hO.trans_eq hf.symm) (hL.trans_eq hf.symm)
    (hd.trans_eq hf.symm) (he.trans_eq hf.symm) (by rw [hf,one_pow];exact hU)
    (hv.trans_eq hf.symm) (hy.trans_eq hf.symm) hz (by linear_combination h)

#print axioms peak_r_tiny
#print axioms peak_w_tiny
#print axioms peak_fifth
#print axioms peak_seven
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakUpper (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

structure PeakUpper (A : ValuationSubring K) (y : Fin 31→DualNumber K)
    (w : RowInput (DualNumber K)) : Prop where
  data : PeakData A.valuation y w
  small : A.valuation w.a.fst<1
  unit : w.f.fst=1
  pole : 1<A.valuation w.t.fst
  size : A.valuation w.s.fst=A.valuation w.t.fst^2
  const : A.valuation w.c.fst<A.valuation w.s.fst

#print axioms PeakUpper

namespace PeakUpper
variable [Algebra PencilField K] (d : PeakUpper A y w) (hc : CenteredAtZero A.valuation)
include d hc

theorem lower :
    A.valuation w.r.snd<1 ∧
      A.valuation ((secW (NormalB.target y) w).coeff 1).snd<1 := by
  let Y := NormalB.target y
  let P := pOf Y (sectionT Y w)
  let v := A.valuation
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have q : v (P.coeff 11).snd<1 := by
    rw [←peak_forced_entry (NormalB.target_top y)]
    exact d.data.entry_small hc d.small
  obtain ⟨o,a,b,l,k,m,p,r,e₁,e₂⟩ := d.data.slots hc d.small
  have hr := peak_r_tiny v w.t.fst w.s.fst w.c.fst w.r.snd _ _ _ _
    d.pole d.size d.const.le h2 o (d.data.prefix_limits hc d.small).1 q a e₁
  exact ⟨hr,peak_w_tiny v w.t.fst w.s.fst w.c.fst w.r.snd w.g.snd _ _ _ _ _ _ _
    d.pole d.size d.const.le h2 hr.le d.data.g b l k m p r e₂⟩

theorem fifth :
    let Y := NormalB.target y
    let v := A.valuation
    let F := peakShift Y w 5
    let n := F.N.snd
    let t := w.t.fst
    let s := w.s.fst
    let g := w.g.snd
    v s^2*v g≤v t^3 ∧ v g<1 ∧
    (v (F.Xs.snd-2*n*w.f.fst)<1 →
      v (t^3*n+2*s*t*n*w.f.fst-s^2*g)<v t^3) := by
  let v := A.valuation
  let Y := NormalB.target y
  let F := peakShift Y w 5
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have h3 : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  obtain ⟨o,l,k,n,e,u,b,x,r,z⟩ := d.data.shift_grade hc d.small 5 (by decide)
  obtain ⟨_,_,_,_,_,_,ht,_,hC,hs,hr⟩ := d.data.pure
  have hF : F.row w.t w.c w.s w.r w.g w.r=0 := by
    rw [←(sectionT_ok (NormalB.target_top y) w).L5]
    exact d.data.raw_form 5 (by decide)
  have h := shift_odd_read F w.t w.c w.s w.r w.g ht hC hs hr hF
  have q := peak_fifth v w.t.fst w.s.fst w.c.fst w.r.snd w.g.snd
    F.O.snd F.L.snd F.D.snd F.N.snd F.Cc.snd F.U.snd F.V.fst F.Xs.snd F.Xr.fst F.Z.fst
    d.pole d.size d.const.le h2 h3 (d.lower hc).1.le d.data.g o.2 l.2 k.2 n.2
    e.2 (u.2.trans (one_mul _).le) b.2 (x.2.trans (one_mul _).le) r.2 z.2 h
  exact ⟨q.1,q.2.1,q.2.2 w.f.fst (by rw [d.unit,map_one])⟩

theorem leading :
    let v := A.valuation
    let Y := NormalB.target y
    let V := secV Y w
    let W := secW Y w
    let U := wbar V W
    v (V.coeff 5-2*W.coeff 1).snd=1 ∧ v (U.coeff 1).snd=1 ∧ v (U.coeff 2).fst≤1 := by
  let v := A.valuation
  let Y := NormalB.target y
  let V := secV Y w
  let W := secW Y w
  have h := actual_second_H_constant (NormalB.target_top y) w
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have h3 : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have q : v (W.coeff 1).snd<1 := (d.lower hc).2
  have hw1 : W.coeff 1=3*w.b-Y.coeff 29 := h.2.2.2.1
  have hv5 : V.coeff 5=Y.coeff 29-2*w.b := h.2.1
  have a : (W.coeff 1).snd=3*w.b.snd-(y 29).snd := by
    rw [hw1,show Y.coeff 29=y 29 from peak_target_coeff y 29]
    change 3*w.b.snd+0*w.b.fst-(y 29).snd=_
    rw [zero_mul,add_zero]
  have hb : v w.b.snd=1 := by
    refine d.data.b.eq_or_lt.resolve_right ?_
    intro k
    have m : v (3*w.b.snd)<1 := by rwa [map_mul,h3,one_mul]
    have j := v.map_sub_lt m q
    rw [a,sub_sub_cancel] at j
    rcases d.data.direction with r|r|r
    · exact j.ne r
    · exact k.ne r
    exact (d.fifth hc).2.1.ne r
  have vp : v (V.coeff 5).snd=1 := by
    have e : (V.coeff 5).snd=w.b.snd-(W.coeff 1).snd := by
      rw [hv5,hw1]
      change (Y.coeff 29).snd-(2*w.b.snd+0*w.b.fst)=
        w.b.snd-(3*w.b.snd+0*w.b.fst-(Y.coeff 29).snd)
      ring
    rw [e,v.map_sub_eq_of_lt_left (q.trans_eq hb.symm),hb]
  obtain ⟨_,_,hv,_,hw,_⟩ := d.data.prefix_grade hc d.small
  have e1 : (wbar V W).coeff 1=V.coeff 5-W.coeff 1 := by
    simp only [wbar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    norm_num
  have e2 : (wbar V W).coeff 2=V.coeff 6-W.coeff 2 := by
    simp only [wbar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    norm_num
  refine ⟨?_,?_,?_⟩
  · change v ((V.coeff 5).snd-(2*(W.coeff 1).snd+0*(W.coeff 1).fst))=1
    rw [zero_mul,add_zero,v.map_sub_eq_of_lt_left (by
      rw [map_mul,h2,one_mul,vp];exact q),vp]
  · rw [e1,TrivSqZeroExt.snd_sub,v.map_sub_eq_of_lt_left (q.trans_eq vp.symm),vp]
  rw [e2,TrivSqZeroExt.fst_sub]
  exact v.map_sub_le (hv 6).2 (hw 2).2

#print axioms lower
#print axioms fifth
#print axioms leading
end PeakUpper
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakColumns (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

omit [CharZero K] in
theorem peak_cubic_snd (a b c l x : DualNumber K) (hx : x.snd=0) :
    (a+x*b+x^2*c+x^3*l).snd=a.snd+b.snd*x.fst+c.snd*x.fst^2+l.snd*x.fst^3 := by
  simp only [pow_succ,pow_zero,one_mul,TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_mul,
    show ∀ u z : DualNumber K, (u*z).snd=u.fst*z.snd+u.snd*z.fst from fun _ _ => rfl,
    hx,zero_mul,mul_zero,add_zero]
  ring

def peakOffset (Y : (DualNumber K)[X]) (w : RowInput (DualNumber K)) :=
  secS Y {w with c:=0,s:=0,r:=0,u:=0}

namespace PeakUpper
variable [Algebra PencilField K] (d : PeakUpper A y w) (hc : CenteredAtZero A.valuation)
include d hc

theorem intercept :
    let v := A.valuation
    let Y := NormalB.target y
    let z := peakOffset Y w
    let x := w.x.fst
    let Q := Y/ₘsectionT Y w
    let b := ((shiftR0 Q (secV Y w)).coeff 5).snd
    v (z.coeff 6).fst≤(max 1 (v x))^3 ∧ v (z.coeff 3).snd≤(max 1 (v x))^3 ∧
    (1<v x → v (z.coeff 5).snd=v x^3) ∧
    (v x<1 → v (z.coeff 5).snd<1 → v b<1) := by
  let v := A.valuation
  let Y := NormalB.target y
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let Q := Y/ₘT
  let z := peakOffset Y w
  let x := w.x.fst
  let b := ((shiftR0 Q V).coeff 5).snd
  let g := secondFiniteValGrade v 1 1 le_rfl
  have hy : Centered Y 32 := NormalB.target_top _
  have ht : Centered T 12 := section_center _ _
  obtain ⟨hT,_,hV,_,hW,_⟩ := d.data.prefix_grade hc d.small
  have hY := d.data.target_grade
  obtain ⟨h0,h1,h2⟩ := pure_reciprocal_pair g hy ht hY hT hV hW
  have h3 := peak_reciprocal_last g hy ht hY hT hV hW
  have hx : w.x.snd=0 := d.data.pure.2.2.2.2.2.1
  have a (i : ℕ) (hi : 4 < i ∨ i=3) :
      (z.coeff i).snd=((shiftR0 Q V).coeff i).snd+
        ((shiftR1 Q V U).coeff i).snd*x+((shiftR2 Q V U).coeff i).snd*x^2+
        ((shiftR3 Q V U).coeff i).snd*x^3 := by
    unfold z peakOffset
    rw [peak_reciprocal hy w i hi]
    exact peak_cubic_snd _ _ _ _ _ hx
  have l : v ((shiftR3 Q V U).coeff 5).snd=1 := by
    rw [show (shiftR3 Q V U).coeff 5= -(2*W.coeff 1-V.coeff 5) from
      (pure_reciprocal_top hy ht).2,neg_sub]
    exact (d.leading hc).1
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · have k := shift_cubic_bound v x ((shiftR0 Q V).coeff 6).fst
        ((shiftR1 Q V U).coeff 6).fst ((shiftR2 Q V U).coeff 6).fst
        ((shiftR3 Q V U).coeff 6).fst 1 (h0 6).2 (h1 6).2 (h2 6).2 (h3 6).2
    rw [one_mul] at k
    unfold peakOffset
    rw [peak_reciprocal hy w 6 (by decide)]
    simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow]
    rw [mul_comm w.x.fst,mul_comm (w.x.fst^2),mul_comm (w.x.fst^3)]
    exact k
  · rw [a 3 (by decide)]
    have k := shift_cubic_bound v x ((shiftR0 Q V).coeff 3).snd
        ((shiftR1 Q V U).coeff 3).snd ((shiftR2 Q V U).coeff 3).snd
        ((shiftR3 Q V U).coeff 3).snd (1*1) (h0 3).2 (h1 3).2 (h2 3).2 (h3 3).2
    rwa [one_mul,one_mul] at k
  · intro t
    rw [a 5 (by decide)]
    exact shift_cubic_pole v _ _ _ _ _ t (h0 5).2 (h1 5).2 (h2 5).2 l
  intro tx e
  rw [a 5 (by decide)] at e
  have small (u : K) (a : v u≤1) (i : ℕ) (hi : i≠0) : v (u*x^i)<1 := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le a).trans_lt (pow_lt_one₀ zero_le tx hi)
  have u1 := small ((shiftR1 Q V U).coeff 5).snd (h1 5).2 1 one_ne_zero
  rw [pow_one] at u1
  have u2 := small ((shiftR2 Q V U).coeff 5).snd (h2 5).2 2 (by decide)
  have u3 := small ((shiftR3 Q V U).coeff 5).snd l.le 3 (by decide)
  have b0 := v.map_sub_lt (v.map_sub_lt (v.map_sub_lt e u3) u2) u1
  simp only [add_sub_cancel_right] at b0
  exact b0

theorem small_J :
    let Y := NormalB.target y
    let T := sectionT Y w
    A.valuation ((lOf Y T).coeff 3-(pOf Y T).coeff 11).snd<1 := by
  let v := A.valuation
  let Y := NormalB.target y
  let T := sectionT Y w
  let Z := sectionT Y {w with x:=0}
  let W := wOf Y T
  have hy : Centered Y 32 := NormalB.target_top _
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have e : v (peakEntry Y w).snd<1 := d.data.entry_small hc d.small
  have b := (d.data.prefix_limits hc d.small).2.1
  have k := (d.lower hc).2
  have a := (d.fifth hc).2.1
  obtain ⟨_,_,_,_,hw,_⟩ := d.data.prefix_grade hc d.small
  have p : v (W.coeff 2*w.g).snd<1 := by
    change v ((W.coeff 2).fst*w.g.snd+(W.coeff 2).snd*w.g.fst)<1
    rw [d.data.pure.2.2.2.2.1,mul_zero,add_zero,map_mul]
    exact (mul_le_of_le_one_left zero_le (hw 2).2).trans_lt a
  have q : v (W.coeff 1*w.f).snd<1 := by
    change v ((W.coeff 1).fst*w.f.snd+(W.coeff 1).snd*w.f.fst)<1
    rw [d.data.pure.2.2.2.1,d.unit,mul_zero,zero_add,mul_one]
    exact k
  have j : v ((lOf Y Z).coeff 3-W.coeff 2*w.g-W.coeff 1*w.f).snd<1 := by
    rw [show W=wOf Y Z from (zero_section_shifts hy w).2.2.1]
    exact b
  rw [TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_sub] at j
  have m := v.map_add_lt (v.map_add_lt j q) p
  rw [sub_add_cancel,sub_add_cancel] at m
  have he : v (half (peakEntry Y w)).snd<1 := by
    have u := congrArg TrivSqZeroExt.snd (two_half (peakEntry Y w))
    change 2*(half (peakEntry Y w)).snd+0*(half (peakEntry Y w)).fst=_ at u
    rw [zero_mul,add_zero] at u
    rw [←u,map_mul,h2,one_mul] at e
    exact e
  have t : (lOf Y T).coeff 3=(lOf Y Z).coeff 3-half (peakEntry Y w) := by
    unfold peakEntry
    rw [(zero_section_shifts hy w).2.2.2.1,(zero_section_shifts hy w).1]
  change v ((lOf Y T).coeff 3-(pOf Y T).coeff 11).snd<1
  rw [t,←peak_forced_entry hy,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_sub]
  exact v.map_sub_lt (v.map_sub_lt m he) e

#print axioms intercept
#print axioms small_J
end PeakUpper
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakOffset (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

omit [CharZero K] in
theorem peak_displaced (a b c f g x u s r J n m : DualNumber K)
    (hx : x.snd=0) (hu : u.snd=0) (hs : s.snd=0) (hr : r.fst=0)
    (e₁ : 0=a+f*u-x*s) (e₂ : 0=b+g*u-x*r)
    (e₃ : 0=c+J*u-x*(s*n+r*m)) :
    a.fst+f.fst*u.fst-x.fst*s.fst=0 ∧
    b.snd+g.snd*u.fst-x.fst*r.snd=0 ∧
    c.snd+J.snd*u.fst-x.fst*(s.fst*n.snd+r.snd*m.fst)=0 := by
  have h₁ := congrArg TrivSqZeroExt.fst e₁.symm
  have h₂ := congrArg TrivSqZeroExt.snd e₂.symm
  have h₃ := congrArg TrivSqZeroExt.snd e₃.symm
  simp only [TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_zero,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    hx,hu,hs,hr,mul_zero,zero_mul,zero_add,add_zero] at h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

#print axioms peak_displaced

namespace PeakUpper
variable [Algebra PencilField K] (d : PeakUpper A y w) (hc : CenteredAtZero A.valuation)
include d hc

theorem offset :
    let v := A.valuation
    let Y := NormalB.target y
    let Q := Y/ₘsectionT Y w
    v ((shiftR0 Q (secV Y w)).coeff 5).snd<1 := by
  let Y := NormalB.target y
  let v := A.valuation
  let z := peakOffset Y w
  let T := sectionT Y w
  let J := (lOf Y T).coeff 3-(pOf Y T).coeff 11
  let U := wbar (secV Y w) (secW Y w)
  have hy : Centered Y 32 := NormalB.target_top _
  obtain ⟨e₁,e₂,_,e₃⟩ := actual_second_corrected_shift hy w
  have j : (lOf Y T).coeff 3-w.x*hOf Y T=J := by unfold J T;rw [(sectionT_ok hy w).P11]
  rw [show (secS Y w).coeff 6=0 from congrFun d.data.solve 1] at e₁
  rw [show (secS Y w).coeff 5=0 from congrFun d.data.solve 2] at e₂
  rw [show (secS Y w).coeff 3=0 from congrFun d.data.solve 3,j] at e₃
  obtain ⟨_,_,_,_,_,hx,_,hu,_,hs,hr⟩ := d.data.pure
  obtain ⟨a,b,c⟩ := peak_displaced (z.coeff 6) (z.coeff 5) (z.coeff 3)
    w.f w.g w.x w.u w.s w.r J (U.coeff 1) (U.coeff 2) hx hu hs hr e₁ e₂ e₃
  have hf : v w.f.fst=1 := by rw [d.unit,map_one]
  have h := d.leading hc
  have g := d.fifth hc
  have r := d.lower hc
  have k := d.intercept hc
  obtain ⟨_,uk,xs⟩ := peak_corrected_bound v _ _ _ _ _ _ _ _ _ _ _ _ hf h.2.1 h.2.2
    (d.small_J hc) g.2.1 r.1.le k.1 k.2.1 k.2.2.1 a b c
  have s1 : 1<v w.s.fst := by rw [d.size];exact one_lt_pow₀ d.pole (by decide)
  have tx : v (w.x.fst*w.s.fst)<v w.s.fst := xs.trans_lt s1
  rw [map_mul] at tx
  have xp : v w.x.fst<1 := (mul_lt_mul_iff_left₀ (zero_lt_one.trans s1)).mp
    (tx.trans_eq (one_mul _).symm)
  apply k.2.2.2 xp
  have B : (z.coeff 5).snd=w.x.fst*w.r.snd-w.g.snd*w.u.fst := by linear_combination b
  rw [B]
  exact v.map_sub_lt
    (by rw [map_mul];exact (mul_le_of_le_one_right zero_le r.1.le).trans_lt xp)
    (by rw [map_mul];exact (mul_le_of_le_one_right zero_le uk).trans_lt g.2.1)

#print axioms offset
end PeakUpper
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
