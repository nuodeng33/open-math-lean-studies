import FirstPoleFreeFrame
import FirstPoleWideThin
import FirstPoleAxisFront
import FirstPoleWideSystem
import FirstPoleFreeEntry

/-! The two displacement columns in the divided odd layer. Recover both lower limits from the projection of the full remainder, with the cross term retained. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
section
open Peak.Wide
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.displacement_profile (x : red A (z*s)=0) :
    Profile A ω (Peak.Wide.B (z*s) (z*r)) 0 (C (red A (z*r/ω))) := by
  have e := Profile.even_term (ω:=ω) (reads.of_le h.shift) 1
  have b := Profile.odd_term h.ne h.small.le (reads.of_le h.reduced_shift) 0
  change Profile A ω (C (z*s)*X^2) (C (red A (z*s))*X^1) 0 at e
  change Profile A ω (C (z*r)*X^1) 0 (C (red A (z*r/ω))*X^0) at b
  simpa only [Peak.Wide.B,x,map_zero,zero_mul,zero_add,pow_zero,mul_one,pow_one] using e.add b h.ne

theorem Window.eleven_zero (p : view A ω P 11=0) :
    reads A (P.coeff 11/ω) 0 ∧ reads A (P.coeff 11) 0 := by
  have q := reads.odd (i:=11) h.ne h.good.p (by decide)
  rw [p] at q
  exact ⟨q,reads.of_lt (((h.good.p 11).2 (by decide)).trans_lt h.small)⟩

theorem Window.twist_profile (p : view A ω P 11=0) :
    Profile A ω (J V P 1 (z*s) (z*r)) (C (-view A ω P 8)) 0 := by
  obtain ⟨p1,p0⟩ := h.eleven_zero p
  have u : reads A (0:K) 0 := ⟨by rw [map_zero];exact zero_le,red_zero _⟩
  have n : reads A (-(1*P.coeff 11)/ω) 0 := by
    rw [one_mul,neg_div]
    simpa only [zero_sub,neg_zero] using u.sub p1
  have b : reads A (-(z*s*P.coeff 11)/ω) 0 := by
    rw [neg_div,mul_div_assoc]
    simpa only [zero_sub,mul_zero,neg_zero] using u.sub ((reads.of_le h.shift).mul p1)
  have c : reads A (-1*(P.coeff 8-V.coeff 5*P.coeff 11)-z*r*P.coeff 11)
      (-view A ω P 8) := by
    have k := (reads.even (i:=8) h.good.p (by decide)).sub
      ((reads.of_le (h.good.v0 5).1).mul p0)
    have v := (reads.of_le (h.linear.trans h.small.le)).mul p0
    simpa only [neg_one_mul,zero_sub,mul_zero,sub_zero] using (u.sub k).sub v
  have q := ((Profile.odd_term h.ne h.small.le n 1).add
    (Profile.odd_term h.ne h.small.le b 0) h.ne).add (Profile.const c) h.ne
  change Profile A ω (C (-(1*P.coeff 11))*X^3+C (-(z*s*P.coeff 11))*X^1+
    C (-1*(P.coeff 8-V.coeff 5*P.coeff 11)-z*r*P.coeff 11))
    (0+0+C (-view A ω P 8)) (C 0*X^1+C 0*X^0+0) at q
  simpa only [Peak.Wide.J,map_zero,zero_mul,zero_add,pow_one] using q

#print axioms Window.displacement_profile
#print axioms Window.twist_profile
end

section
open Peak.Wide
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.slope_profile (x : red A (z*s)=0) (p : view A ω P 11=0) :
    let f := shadow A ω
    let y := red A (z*r/ω)
    Profile A ω (slope V L P z 1 (z*s) (z*r)) (-(2*f L 0))
      (2*C y*f V 0-2*f L 1) := by
  have d := h.displacement_profile x
  have n := h.ne
  have b := h.small
  have i := Profile.of_good h.good.v0
  have v := Profile.of_good h.good.p
  have l := Profile.of_good h.good.l
  have t := Profile.const (ω:=ω) (reads.of_lt h.tiny)
  have two : Profile A ω (2:K[X]) 2 0 := Profile.two
  have r : Profile A ω (C (P.coeff 11)*X^3) 0 0 := by
    have u := Profile.odd_term n b.le (h.eleven_zero p).1 1
    change Profile A ω (C (P.coeff 11)*X^3) 0 (C 0*X^1) at u
    simpa only [map_zero,zero_mul] using u
  have a := ((two.mul d n b).mul i n b).sub (t.mul v n b) n
  have q := (a.sub (two.mul l n b) n).add r n
  simpa only [Peak.Wide.slope,zero_mul,mul_zero,zero_add,add_zero,zero_sub,sub_zero,one_mul,mul_one,
    map_zero,map_ofNat] using q

#print axioms Window.slope_profile
end

section
open Peak.Wide
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.lower_profile (x : red A (z*s)=0) (p : view A ω P 11=0) :
    let f := shadow A ω
    let y := red A (z*r/ω)
    let d := C (-view A ω P 8)
    Profile A ω (lower T V W L P O z 1 (z*s) (z*r))
      (-(f W 0*f L 0)-f W 0*d)
      (-((f W 1+2*C y)*f L 0+f W 0*f L 1)-(f W 1+C y)*d) := by
  have u := h.displacement_profile x
  have j := h.twist_profile p
  have n := h.ne
  have b := h.small
  have i := Profile.of_good h.good.v0
  have v := Profile.of_good h.good.p
  have l := Profile.of_good h.good.l
  have w := Profile.of_good h.good.w
  have a := Profile.of_good h.good.t
  have o := Profile.of_good h.good.o
  have t := Profile.const (ω:=ω) (reads.of_lt h.tiny)
  have two : Profile A ω (2:K[X]) 2 0 := Profile.two
  have s0 := Profile.const (ω:=ω) (reads.of_le h.shift)
  rw [x] at s0
  have e := w.add u n
  have q := w.add (two.mul u n b) n
  have sq := ((u.mul u n b).mul i n b).sub ((s0.mul s0 n b).mul a n b) n
  have qd := (sq.sub (q.mul l n b) n).sub (e.mul j n b) n
  have ln := (e.mul v n b).add (a.mul j n b) n
  have all := (qd.sub (t.mul ln n b) n).add ((t.mul t n b).mul o n b) n
  simpa only [Peak.Wide.lower,Peak.Wide.quad,Peak.Wide.lin,Peak.Wide.Q,Peak.Wide.E,pow_two,map_mul,map_one,map_ofNat,map_zero,zero_mul,
    mul_zero,one_mul,mul_one,zero_add,add_zero,zero_sub,sub_zero] using all

#print axioms Window.lower_profile
end
end

section
section

section
variable {E : Type} [Field E]

def sixthProfile (v : ℕ → E) (a : E[X]) := a.coeff 3-a.coeff 4*v 6
def fifth (v : ℕ → E) (a b : E[X]) := b.coeff 2-a.coeff 4*v 5
def blend (v w : ℕ → E) (a b : E[X]) :=
  b.coeff 1-a.coeff 4*v 3-w 2*fifth v a b-w 1*sixthProfile v a

end

def threeCut (ω : K) (V W R : K[X]) :=
  cut V 3 R/ω-W.coeff 2*(cut V 5 R/ω)-W.coeff 1/ω*cut V 6 R

variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable {R : K[X]} {a b : (ResidueField A)[X]}

theorem Profile.projection (q : Profile A ω R a b) (hn : ω≠0)
    (hv : (parityGrade A.valuation (A.valuation ω)).Good V)
    (hw : (parityGrade A.valuation (A.valuation ω)).Good W) :
    let v := view A ω V
    let w := view A ω W
    reads A (cut V 6 R) (sixthProfile v a) ∧
      reads A (cut V 5 R/ω) (fifth v a b) ∧
      reads A (threeCut ω V W R) (blend v w a b) := by
  intro v w
  have r8 : reads A (R.coeff 8) (a.coeff 4) := by
    rw [←q.even,shadow_coeff]
    exact reads.even q.grade (by decide)
  have r6 : reads A (R.coeff 6) (a.coeff 3) := by
    rw [←q.even,shadow_coeff]
    exact reads.even q.grade (by decide)
  have r5 : reads A (R.coeff 5/ω) (b.coeff 2) := by
    rw [←q.odd,shadow_coeff]
    exact reads.odd hn q.grade (by decide)
  have r3 : reads A (R.coeff 3/ω) (b.coeff 1) := by
    rw [←q.odd,shadow_coeff]
    exact reads.odd hn q.grade (by decide)
  have s6 : reads A (cut V 6 R) (sixthProfile v a) :=
    r6.sub (r8.mul (reads.even (i:=6) hv (by decide)))
  have s5 : reads A (cut V 5 R/ω) (fifth v a b) := by
    rw [cut,sub_div,mul_div_assoc]
    exact r5.sub (r8.mul (reads.odd (i:=5) hn hv (by decide)))
  have s3 : reads A (cut V 3 R/ω) (b.coeff 1-a.coeff 4*v 3) := by
    rw [cut,sub_div,mul_div_assoc]
    exact r3.sub (r8.mul (reads.odd (i:=3) hn hv (by decide)))
  have k := reads.even (i:=2) hw (by decide)
  have l := reads.odd (i:=1) hn hw (by decide)
  exact ⟨s6,s5,(s3.sub (k.mul s5)).sub (l.mul s6)⟩

#print axioms Profile.projection
end

section

open MultiplicationBudget.BReflection.QuarterRank
section
variable {E : Type} [Field E]
variable {v w : ℕ → E}

theorem slope_values (a b c : E[X]) (y : E)
    (f : a.coeff 3=0) (e : a.coeff 4=0)
    (j : b.coeff 1=w 2*b.coeff 2) :
    let u := -(2*a)
    let h := 2*C y*c-2*b
    sixthProfile v u=0 ∧ blend v w u h=2*y*(c.coeff 1-w 2*c.coeff 2) := by
  intro u h
  simp only [blend,fifth,sixthProfile,u,h,coeff_neg,coeff_ofNat_mul,coeff_sub,
    mul_assoc,coeff_C_mul,f,e,j]
  constructor <;> ring

theorem lower_values (a b m n : E[X]) (y d : E)
    (m2 : m.coeff 2=1) (m1 : m.coeff 1=w 2)
    (m3 : m.coeff 3=0) (m4 : m.coeff 4=0)
    (n0 : n.coeff 0=w 1) (n1 : n.coeff 1=0) (n2 : n.coeff 2=0)
    (k : v 6=2*w 2) (h : v 3=v 5*w 2)
    (f : a.coeff 3=0) (e : a.coeff 4=0) (j : b.coeff 1=w 2*b.coeff 2) :
    let u := -(m*a)-m*C d
    let o := -((n+2*C y)*a+m*b)-(n+C y)*C d
    let L := a.coeff 1-a.coeff 2*w 2
    sixthProfile v u= -L ∧ blend v w u o= -2*y*L+w 2^3*b.coeff 2 := by
  intro u o L
  simp only [blend,fifth,sixthProfile,u,o,L,coeff_neg,coeff_add,coeff_sub,
    PairRows.slot1,PairRows.slot2,PairRows.slot3,PairRows.slot4,coeff_ofNat_mul,
    coeff_C,m1,m2,m3,m4,n0,n1,n2,k,h,f,e,j]
  constructor <;> norm_num <;> ring

#print axioms slope_values
#print axioms lower_values
end
end
end

section
section
open Peak.Wide
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.leading_columns (ex : red A (z*s)=0) (p : view A ω P 11=0)
    (hk : firstK (view A ω V) (view A ω W)=0)
    (dh : directionH (view A ω V) (view A ω W)=0)
    (dj : directionJ (view A ω W) (view A ω L)=0)
    (f : view A ω L 6=0) :
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let y := red A (z*r/ω)
    let a := l 2-l 4*w 2
    let B := lower T V W L P O z 1 (z*s) (z*r)
    let U := slope V L P z 1 (z*s) (z*r)
    reads A (cut V 6 B) (-a) ∧
      reads A (threeCut ω V W B) (-2*y*a+w 2^3*l 5) ∧
      reads A (cut V 6 U) 0 ∧
      reads A (threeCut ω V W U) (2*y*(v 2-w 2*v 4)) := by
  intro v w l y a B U
  let q := shadow A ω
  let m := q W 0
  let n := q W 1
  let i := q L 0
  let j := q L 1
  have k : v 6=2*w 2 := sub_eq_zero.mp hk
  have d : v 3=v 5*w 2 := by
    change directionH v w=0 at dh
    unfold directionH at dh
    linear_combination dh+w 1*k
  have f3 : i.coeff 3=0 := by rw [show i=shadow A ω L 0 from rfl,shadow_coeff];exact f
  have f4 : i.coeff 4=0 := by
    change (shadow A ω L 0).coeff 4=0
    rw [shadow_coeff,view,coeff_eq_zero_above h.deg (by decide),layer_zero]
  have j1 : j.coeff 1=w 2*j.coeff 2 := by
    change (shadow A ω L 1).coeff 1=w 2*(shadow A ω L 1).coeff 2
    rw [shadow_coeff,shadow_coeff]
    change directionJ w l=0 at dj
    change l 6=0 at f
    rw [directionJ,f,mul_zero,sub_zero,sub_eq_zero] at dj
    exact dj
  have m2 : m.coeff 2=1 := by
    change (shadow A ω W 0).coeff 2=1
    rw [shadow_coeff,view,show 2*2+0=4 by rfl,h.quart.top,layer_even _ _ (by decide),red_one]
  have m1 : m.coeff 1=w 2 := shadow_coeff W 0 1
  have m3 : m.coeff 3=0 := by
    change (shadow A ω W 0).coeff 3=0
    rw [shadow_coeff,view,coeff_eq_zero_above h.quart.degree.le (by decide),layer_zero]
  have m4 : m.coeff 4=0 := by
    change (shadow A ω W 0).coeff 4=0
    rw [shadow_coeff,view,coeff_eq_zero_above h.quart.degree.le (by decide),layer_zero]
  have n0 : n.coeff 0=w 1 := shadow_coeff W 1 0
  have n1 : n.coeff 1=0 := by
    change (shadow A ω W 1).coeff 1=0
    rw [shadow_coeff,view,show 2*1+1=4-1 by rfl,h.quart.prev (by decide),layer_zero]
  have n2 : n.coeff 2=0 := by
    change (shadow A ω W 1).coeff 2=0
    rw [shadow_coeff,view,coeff_eq_zero_above h.quart.degree.le (by decide),layer_zero]
  obtain ⟨s6,t0⟩ := slope_values (v:=v) i j (q V 0) y f3 f4 j1
  obtain ⟨b6,c0⟩ := lower_values i j m n y (-view A ω P 8) m2 m1 m3 m4 n0 n1 n2 k d f3 f4 j1
  obtain ⟨c6,_,c3⟩ := (h.lower_profile ex p).projection h.ne h.good.v0 h.good.w
  obtain ⟨r6,_,r3⟩ := (h.slope_profile ex p).projection h.ne h.good.v0 h.good.w
  dsimp only [q,m,n,i,j] at b6 c0 s6 t0
  simp only [shadow_coeff] at b6 c0 t0
  exact ⟨⟨c6.1,c6.2.trans b6⟩,⟨c3.1,c3.2.trans c0⟩,
    ⟨r6.1,r6.2.trans s6⟩,⟨r3.1,r3.2.trans t0⟩⟩

#print axioms Window.leading_columns
end

section
open Peak.Wide
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.leading_equations :
    let B := lower T V W L P O z 1 (z*s) (z*r)
    let U := slope V L P z 1 (z*s) (z*r)
    t*(V.coeff 6-2*W.coeff 2)=3*s-cut V 6 B-z*c*cut V 6 U ∧
      t*(adjustedH V W/ω)=4*s*(z*r/ω)-threeCut ω V W B-z*c*threeCut ω V W U := by
  intro B U
  obtain ⟨_,c6,c5,c3⟩ := cube_slots h.oct h.quart 1 (z*s) (z*r)
  have e6 := h.normalized 6 (by decide)
  have e5 := h.normalized 5 (by decide)
  have e3 := h.normalized 3 (by decide)
  rw [c6] at e6
  rw [c5] at e5
  rw [c3] at e3
  change 1^2*(3*(z*s)-1*(V.coeff 6-2*W.coeff 2))=z*cut V 6 B+z^2*c*cut V 6 U at e6
  change 1^2*(3*(z*r)-1*(V.coeff 5-2*W.coeff 1))=z*cut V 5 B+z^2*c*cut V 5 U at e5
  change 1^3*(2*W.coeff 2*W.coeff 1-V.coeff 3)+
    3*1^2*(z*s*W.coeff 1+z*r*W.coeff 2)+4*1*(z*s)*(z*r)=
      z*cut V 3 B+z^2*c*cut V 3 U at e3
  constructor
  · apply mul_left_cancel₀ h.inv_ne
    rw [←mul_assoc,h.inv,one_mul]
    linear_combination -e6
  apply mul_left_cancel₀ h.inv_ne
  rw [←mul_assoc,h.inv,one_mul]
  unfold adjustedH threeCut
  linear_combination -e3/ω+W.coeff 1*e6/ω+W.coeff 2*e5/ω

#print axioms Window.leading_equations
end

section
open Peak.Wide
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.linear_limits [CharZero (ResidueField A)]
    (ex : red A (z*s)=0) (p : view A ω P 11=0)
    (hk : firstK (view A ω V) (view A ω W)=0)
    (dh : directionH (view A ω V) (view A ω W)=0)
    (dj : directionJ (view A ω W) (view A ω L)=0)
    (f : view A ω L 6=0)
    (c0 : A.valuation (z*c)≤1) (s0 : A.valuation s≤1)
    (d : view A ω V 2-view A ω V 4*view A ω W 2+view A ω W 2^3=0)
    (ey : red A (z*r/ω)= -8/3)
    (es : red A s= -3*(view A ω L 2-view A ω L 4*view A ω W 2)/8)
    (ec : red A (z*c)= -3*view A ω L 5/16) :
    let a := view A ω L 2-view A ω L 4*view A ω W 2
    reads A (t*(V.coeff 6-2*W.coeff 2)) (-a/8) ∧
      reads A (t*(adjustedH V W/ω)) (-4*a/3) := by
  intro a
  obtain ⟨b6,b3,u6,u3⟩ := h.leading_columns ex p hk dh dj f
  have cn := reads.of_le c0
  have sn := reads.of_le s0
  have yn := reads.of_le h.reduced_shift
  have r := ((triple sn).sub b6).sub (cn.mul u6)
  have w := ((((natural (A:=A) 4).mul sn).mul yn).sub b3).sub (cn.mul u3)
  have eq6 := h.leading_equations.1
  have eq3 := h.leading_equations.2
  rw [eq6,eq3]
  refine ⟨⟨r.1,?_⟩,⟨w.1,?_⟩⟩
  · have e := r.2
    rw [es] at e
    unfold a
    linear_combination e
  have e := w.2
  have kd : view A ω V 2=view A ω V 4*view A ω W 2-view A ω W 2^3 := by
    linear_combination d
  rw [kd,es,ey,ec] at e
  unfold a
  linear_combination e

#print axioms Window.linear_limits
end
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

/-! In the first direction the label ratio times the quartic parameter is integral and the auxiliary parameter grows more slowly than the quartic one. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

omit [CharZero K] in
theorem label_unit (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) :
    let Y := AffineB.F x.val
    A.valuation ((8*Y.coeff 27-7*Y.coeff 30*Y.coeff 29)/parameter K)=1 := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro Y
  have ta := natural (A:=A) 8
  have tb := natural (A:=A) 7
  have y0 := target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl
  have tau := parameter_ne K
  have h27 := reads.odd (i:=27) tau y0 (by decide)
  have h29 := reads.odd (i:=29) tau y0 (by decide)
  have h30 := reads.even (i:=30) y0 (by decide)
  change reads A (Y.coeff 27/parameter K) (view A (parameter K) Y 27) at h27
  change reads A (Y.coeff 29/parameter K) (view A (parameter K) Y 29) at h29
  change reads A (Y.coeff 30) (view A (parameter K) Y 30) at h30
  have r := ((ta.mul h27).sub ((tb.mul h30).mul h29))
  rw [show view A (parameter K) Y 27=red A (constants K 27) from target_readout A x 27,
      show view A (parameter K) Y 29=red A (constants K 29) from target_readout A x 29,
      show view A (parameter K) Y 30=red A (constants K 30) from target_readout A x 30] at r
  rw [sub_div,mul_div_assoc,mul_div_assoc (7*_)]
  exact val_unit r (mixed_label_ne (residual_labels hc))

#print axioms label_unit
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem fast_ratio (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) {ω : K} :
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    Window A ω T V W L P (Y%ₘT) a.t a.c a.s a.r a.t⁻¹ →
    view A ω P 11=0 →
    A.valuation (a.t*(V.coeff 6-2*W.coeff 2))≤1 →
    A.valuation (a.t*(adjustedH V W/ω))=1 →
    A.valuation (a.t*parameter K/ω)≤1 ∧ A.valuation (a.t⁻¹*a.x)<1 := by
  intro a Y T V W L P h p k e
  have hp : A.valuation (P.coeff 11/ω)<1 := by
    have r := (h.eleven_zero p).1
    exact (red_vanish r.1).mp r.2
  have prod : a.x*(adjustedH V W/ω)=P.coeff 11/ω := (original_products x.val ω).1
  have sm : A.valuation (a.t⁻¹*a.x)<1 := by
    have t : a.t⁻¹*a.x*(a.t*(adjustedH V W/ω))=P.coeff 11/ω := by
      rw [←prod]
      linear_combination a.x*(adjustedH V W/ω)*h.inv
    rw [←t,map_mul,e,mul_one] at hp
    exact hp
  refine ⟨?_,sm⟩
  have a0 := (leading_equations (show Centered Y 32 from AffineB.F_top _) a).2.2
  change 24*adjustedH V W-15*(V.coeff 6-2*W.coeff 2)*(V.coeff 5-2*W.coeff 1)=
    8*Y.coeff 27-7*Y.coeff 30*Y.coeff 29 at a0
  have b := (reads.odd (i:=5) h.ne h.good.v0 (by decide)).sub
    (reads.odd (i:=1) h.ne h.good.w (by decide)).twice
  have r := ((natural (A:=A) 24).mul (reads.of_le e.le)).sub
    (((natural (A:=A) 15).mul (reads.of_le k)).mul b)
  have j : A.valuation ((8*Y.coeff 27-7*Y.coeff 30*Y.coeff 29)/parameter K)=1 := label_unit hc x
  have eq : a.t*parameter K/ω*((8*Y.coeff 27-7*Y.coeff 30*Y.coeff 29)/parameter K)=
      24*(a.t*(adjustedH V W/ω))-15*(a.t*(V.coeff 6-2*W.coeff 2))*
      (V.coeff 5/ω-2*(W.coeff 1/ω)) := by
    rw [←a0]
    field_simp [parameter_ne K,h.ne]
  rw [←mul_one (A.valuation (a.t*parameter K/ω)),←j,←map_mul,eq,j]
  simpa using r.1

#print axioms fast_ratio
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
