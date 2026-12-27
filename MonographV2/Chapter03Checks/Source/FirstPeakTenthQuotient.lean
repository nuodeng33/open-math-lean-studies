import FirstPeakTenthIntegral
import FirstPeakCubic
import FirstPeakTenthShift
import FirstPeakTied

/-! Take the same triangular differences on the cubic and affine quotient columns, retaining their odd valuation bounds. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {x u a b c d k : K}

theorem subtract (h : Line v x u a b) (l : Line v x u c d) (s : v k≤1) :
    Line v x u (a-k*c) (b-k*d) := by
  refine ⟨v.map_sub_le h.coefficient (Six.times_bounded _ s l.coefficient),
    v.map_sub_le h.slope (Six.times_bounded _ s l.slope),?_⟩
  rw [show x^3*(a-k*c)+(b-k*d)*u=(x^3*a+b*u)-k*(x^3*c+d*u) by ring]
  apply v.map_sub_le h.estimate
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le s).trans l.estimate

theorem test (h : Line v x u a b) (l : Line v x u c d)
    (ha : v a=1) (hc : v c<1) (hx : 1<v x) : v d<1 := by
  by_contra! e
  have hd := le_antisymm l.slope e
  have m : v (a*d-b*c)=1 := by
    have lt : v (b*c)<1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le h.slope).trans_lt hc
    have one : v (a*d)=1 := by rw [map_mul,ha,hd,one_mul]
    have q := v.map_sub_le one.le lt.le
    apply q.eq_of_not_lt
    intro o
    have j := v.map_add_lt o lt
    rw [sub_add_cancel,one] at j
    exact lt_irrefl _ j
  exact hx.not_ge (h.bound l m).1

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {o : K}
    (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (s : A.valuation w.s≤1) (r : A.valuation w.r≤A.valuation o)
include m h hc s r

theorem odd_line (i : ℕ) (hi : i=5 ∨ i=3) :
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    let P := pOf Y T
    let L := lOf Y T
    Line A.valuation w.x w.u ((shiftR3 Q V U).coeff i/o)
      ((L.coeff i-(if i=3 then P.coeff 11 else 0))/o) := by
  let v := A.valuation
  let g := parityGrade v (v o)
  let T := sectionT Y w
  let V := vOf Y T
  let P := pOf Y T
  have z := graded m h hc
  obtain ⟨c0,c1,c2,c3,u⟩ := graded_four g h.center (section_center Y w)
    (targetGood m h) z.t z.v0 z.w
  have sh := graded_shift g (s:=w.s) (r:=w.r) ⟨s,fun j => False.elim (by omega)⟩
    ⟨r.trans m.small.le,fun _ => r⟩ u i (.inr hi)
  have scaled {a : K} (e : g.pure i a) : v (a/o)≤1 := by
    rw [map_div₀,div_le_one₀ (v.pos_iff.mpr m.nz)]
    exact e.2 (by omega)
  have pr : g.pure i (if i=3 then P.coeff 11 else 0) := by
    split
    · exact g.period (by omega) (z.p 11)
    exact g.zero i
  have b := g.add (z.l i) (g.neg pr)
  rw [←sub_eq_add_neg] at b
  refine make_line _ (scaled (c3 i)) (scaled b) (scaled (c0 i)) (scaled (c1 i))
    (scaled (c2 i)) (scaled sh) ?_
  have e := cubic_row h.center w h.solve i (.inr hi)
  dsimp only at e
  linear_combination (norm := ring) o⁻¹*e

theorem columns :
    let T := sectionT Y w
    let V := secV Y w
    let W := secW Y w
    let c := V.coeff 6-2*W.coeff 2
    let l := (V.coeff 5-2*W.coeff 1)/o
    Line A.valuation w.x w.u c w.f ∧ Line A.valuation w.x w.u l (w.g/o) ∧
      Line A.valuation w.x w.u (2*c*l-hOf Y T/o) ((Constant.J Y w-entry Y w)/o) := by
  let T := sectionT Y w
  let V := secV Y w
  let W := secW Y w
  let c := V.coeff 6-2*W.coeff 2
  let l := (V.coeff 5-2*W.coeff 1)/o
  have even : Line A.valuation w.x w.u c w.f := (h.lines hc s (r.trans m.small.le)).1
  have fifth := odd_line m h hc s r 5 (by decide)
  have third := odd_line m h hc s r 3 (by decide)
  obtain ⟨_,a,b,e,f,_⟩ := top_three h.center (section_center Y w)
  dsimp only at fifth third
  rw [a,ite_eq_right (by decide),sub_zero,(sectionT_ok h.center w).L5] at fifth
  rw [b,e,f,ite_eq_left rfl] at third
  have z := graded m h hc
  have k : A.valuation (W.coeff 1/o)≤1 := by
    rw [map_div₀,div_le_one₀ (A.valuation.pos_iff.mpr m.nz)]
    exact (z.w 1).2 (by decide)
  have row := subtract (subtract third fifth (z.w 2).1) even k
  refine ⟨even,fifth,?_⟩
  change Line _ _ _ (2*c*l-hOf Y T/o) ((Constant.J Y w-entry Y w)/o)
  have left : (2*(V.coeff 5-W.coeff 1)*(V.coeff 6-W.coeff 2)-V.coeff 3)/o-
      W.coeff 2*l-W.coeff 1/o*c=2*c*l-hOf Y T/o := by
    dsimp only [c,l,W,V,secW,secV,hOf,T]
    ring
  have right : ((lOf Y T).coeff 3-(pOf Y T).coeff 11)/o-W.coeff 2*(w.g/o)-
      W.coeff 1/o*w.f=(Constant.J Y w-entry Y w)/o := by
    dsimp only [Constant.J,entry,T,W]
    ring
  rw [←left,←right]
  exact row

#print axioms subtract
#print axioms test
#print axioms odd_line
#print axioms columns
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Under the measured odd bound on the linear displacement, the two quotient parameters are bounded at the tenth unit. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (s : A.valuation w.s≤1) (r : A.valuation w.r≤A.valuation o) (a : w.a=1)
include m h hc s r a

theorem no_alpha [CharZero (ResidueField A)] : A.valuation w.x≤1 := by
  by_contra! x
  let v := A.valuation
  let V := secV Y w
  let W := secW Y w
  let c := V.coeff 6-2*W.coeff 2
  let l := (V.coeff 5-2*W.coeff 1)/o
  let u := red A (Y.coeff 29/o)
  let z := pointed A w o
  let p := red A (entry Y w/o)
  let j := J 1 u z.b z.d p
  have y := independent_head m h hc a
  obtain ⟨rel,zero⟩ := (pivot m h hc).2.2 a x
  have rel' : 3*u-8*z.b=0 := sub_eq_zero.mpr rel
  obtain ⟨u0,b0,_,p0⟩ := sizes m
  obtain ⟨i,k,e,_⟩ := actual_second_H_constant h.center w
  have ce : c=3*Y.coeff 30-8 := by
    unfold c
    change (vOf Y (sectionT Y w)).coeff 6-2*(wOf Y (sectionT Y w)).coeff 2=_
    rw [i,e,a];ring
  have le : l=3*(Y.coeff 29/o)-8*(w.b/o) := by
    unfold l
    change ((vOf Y (sectionT Y w)).coeff 5-2*(wOf Y (sectionT Y w)).coeff 1)/o=_
    rw [k,(actual_second_H_constant h.center w).2.2.2.1];ring
  have small : v l<1 := by
    have b := reads.of_le b0
    have z0 := reads.of_le u0
    have e := ((z0.twice.add z0).sub b.twice.twice.twice)
    have eq : 2*(Y.coeff 29/o)+Y.coeff 29/o-2*(2*(2*(w.b/o)))=l := by rw [le];ring
    rw [eq] at e
    apply (red_vanish e.1).mp
    rw [e.2]
    change 2*u+u-2*(2*(2*z.b))=0
    linear_combination rel'
  have unit : v c=1 := by
    have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
    have eight : v 8=1 := by simpa using hc.integer_unit 8 (by decide)
    have k0 : v (3*Y.coeff 30)<1 := by rw [map_mul,three,one_mul];exact h.small 30
    rw [ce]
    apply (v.map_sub_le k0.le eight.le).eq_of_not_lt
    intro f
    have t := v.map_sub_lt k0 f
    rw [sub_sub_cancel,eight] at t
    exact lt_irrefl _ t
  have zu : v (hOf Y (sectionT Y w)/o)<1 := by
    have q : v (w.x*(hOf Y (sectionT Y w)/o))≤1 := by
      rw [←mul_div_assoc,←(sectionT_ok h.center w).P11]
      exact p0
    rw [map_mul] at q
    by_contra! t
    exact q.not_gt (x.trans_le (le_mul_of_one_le_right zero_le t))
  obtain ⟨i6,i5,i3⟩ := columns m h hc s r
  have g : z.g=0 := (red_vanish i5.slope).mpr (test i6 i5 unit small x)
  have k3 : v (2*c*l-hOf Y (sectionT Y w)/o)<1 := by
    apply v.map_sub_lt _ zu
    have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
    rw [map_mul,map_mul,two,unit,one_mul,one_mul]
    exact small

  have strict := test i6 i3 unit k3 x
  have j0 := read_j m h hc
  dsimp only at j0
  have one : z.a=1 := by change red A w.a=1;rw [a,red_one]
  rw [one] at j0
  have j1 : j=p := by
    refine j0.2.symm.trans ((red_congr j0.1 p0).mpr ?_)
    rw [←sub_div]
    exact strict
  exact nontrivial y rel' g (j1.symm.trans zero) zero

theorem no_u [CharZero (ResidueField A)] (sg : Signs (red A w.d) (red A w.x)) :
    A.valuation w.u≤1 := by
  have x := no_alpha m h hc s r a
  by_contra! v
  let z := pointed A w o
  let u := red A (Y.coeff 29/o)
  let p := red A (entry Y w/o)
  have y := independent_head m h hc a
  obtain ⟨_,i5,i3⟩ := columns m h hc s r
  have g : z.g=0 := (red_vanish i5.slope).mpr (i5.slope_small x v)
  have e := (split_profile m h hc).1 x
  have t := read_j m h hc
  dsimp only at t e
  have q : z.a=1 := by change red A w.a=1;rw [a,red_one]
  rw [q] at t e
  have j : J 1 u z.b z.d p=p := by
    rw [←t.2,red_congr t.1 (sizes m).2.2.2,←sub_div]
    exact i3.slope_small x v
  exact large_quotient y _ sg.2.2 g (by linear_combination e.2) j e.1

omit m h s r a in
theorem quotient {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hs : supports A.valuation q σ) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)
    (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1)
    (t : A.valuation (inputAt (original K σ) ρ).t≤1)
    (r : let w := inputAt (original K σ) ρ
         let Y := targetAt (original K σ) ρ
         A.valuation w.r≤max (A.valuation (Y.coeff 29)) (max (A.valuation w.b) (A.valuation w.g))) :
    let w := inputAt (original K σ) ρ
    A.valuation w.x≤1 ∧ A.valuation w.u≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨o,m⟩ := choose h hc b g
  have u := h.model hc
  obtain ⟨s,_⟩ := ten_small hc hs ho h a b g t
  have l := r.trans_eq (pivot m u hc).1.symm
  have x := no_alpha m u hc s l a
  exact ⟨x,no_u m u hc s l a (physical hs ho a u.d x)⟩

#print axioms no_alpha
#print axioms no_u
#print axioms quotient
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
