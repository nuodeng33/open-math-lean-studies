import SecondPoleLinkJetClear
import SecondFiniteHighTriple
import SecondOriginalHighQuadratic
import SecondPoleLinkJetLinear

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

def jetReset (w : RowInput R) : RowInput R :=
  {w with x:=0,u:=2*w.t,c:=0,s:=0,r:=0}

def mixed8 (Y P : R[X]) := 8*P.coeff 3-Y.coeff 29*P.coeff 6-Y.coeff 30*P.coeff 5

def jetOffset (Y : R[X]) (w : RowInput R) :=
  let Z := sectionT Y {w with x:=0}
  let Q := Y/ₘZ
  let V := vOf Y Z
  let U := wbar V (wOf Y Z)
  shiftR1 Q V U+C w.x*shiftR2 Q V U+C (w.x^2)*shiftR3 Q V U

theorem jet_offset_raw {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (hx : w.x*(w.x*hOf Y (sectionT Y {w with x:=0}))=0)
    (j : ℕ) (hj : 4<j ∨ j=3) :
    let z := jetReset w
    (secS Y {w with c:=0,s:=0,r:=0,u:=0}).coeff j-
      (secS Y {z with c:=0,s:=0,r:=0,u:=0}).coeff j=w.x*(jetOffset Y w).coeff j := by
  let z := jetReset w
  have hz : z.x*(z.x*hOf Y (sectionT Y {z with x:=0}))=0 := by
    change 0*(0*_)=(0:R)
    rw [zero_mul]
  dsimp only
  rw [reciprocal_on_zero_section hy w hx j hj,reciprocal_on_zero_section hy z hz j hj,
    jetOffset,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
  let Z := sectionT Y {w with x:=0}
  let Q := Y/ₘZ
  let V := vOf Y Z
  let U := wbar V (wOf Y Z)
  let r := (shiftR0 Q V).coeff j
  let a := (shiftR1 Q V U).coeff j
  let b := (shiftR2 Q V U).coeff j
  let c := (shiftR3 Q V U).coeff j
  change r+w.x*a+w.x^2*b+w.x^3*c-(r+0*a+0^2*b+0^3*c)=w.x*(a+w.x*b+w.x^2*c)
  ring

theorem jet_high_change {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (hx : w.x*(w.x*hOf Y (sectionT Y {w with x:=0}))=0)
    (hs : w.x*w.s=0) (hr : w.x*w.r=0) :
    let Z := sectionT Y {w with x:=0}
    let P := secS Y w-secS Y (jetReset w)
    let d := w.u-2*w.t
    let M := jetOffset Y w
    P.coeff 7=w.x*finiteHighTriple Y w 1 ∧
    P.coeff 6=w.x*M.coeff 6+d*w.f ∧
    P.coeff 5=w.x*M.coeff 5+d*w.g ∧
    mixed8 Y P=w.x*mixed8 Y M+d*(8*(lOf Y Z).coeff 3-Y.coeff 29*w.f-Y.coeff 30*w.g)-
      4*w.x*finiteHighTriple Y w 2*w.u := by
  let z := jetReset w
  let T := sectionT Y w
  let Z := sectionT Y {w with x:=0}
  let M := jetOffset Y w
  let e := w.x*hOf Y Z
  let L := (lOf Y Z).coeff 3
  let K := secS Y {w with c:=0,s:=0,r:=0,u:=0}
  let B := secS Y {z with c:=0,s:=0,r:=0,u:=0}
  let P := secS Y w
  let P₀ := secS Y z
  have d6 : K.coeff 6-B.coeff 6=w.x*M.coeff 6 := jet_offset_raw hy w hx 6 (by decide)
  have d5 : K.coeff 5-B.coeff 5=w.x*M.coeff 5 := jet_offset_raw hy w hx 5 (by decide)
  have d3 : K.coeff 3-B.coeff 3=w.x*M.coeff 3 := jet_offset_raw hy w hx 3 (by decide)
  obtain ⟨hh,hv,hw,hl,h7⟩ := zero_section_shifts hy w
  change hOf Y T=hOf Y Z at hh
  change vOf Y T=vOf Y Z at hv
  change wOf Y T=wOf Y Z at hw
  change (lOf Y T).coeff 3=L-half e at hl
  change (pOf Y T).coeff 7=(pOf Y Z).coeff 7+e*(vOf Y Z).coeff 4 at h7
  have hx' : w.x*half e=0 := by
    rw [half,mul_left_comm,show w.x*e=0 from hx,mul_zero]
  obtain ⟨a,b,c,_⟩ := actual_second_corrected_shift hy w
  obtain ⟨a₀,b₀,c₀,_⟩ := actual_second_corrected_shift hy z
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · have h := high_eq_seven hy w
    change P.coeff 7=(pOf Y T).coeff 7+w.x*((lOf Y T).coeff 3-
      (wOf Y T).coeff 2*w.g-(wOf Y T).coeff 1*w.f)-(vOf Y T).coeff 4*w.x*hOf Y T at h
    have h₀ : P₀.coeff 7=(pOf Y Z).coeff 7 := by
      have hh₀ := high_eq_seven hy z
      dsimp only at hh₀
      rw [show z.x=0 from rfl,zero_mul,mul_zero,zero_mul,add_zero,sub_zero] at hh₀
      exact hh₀
    change (P-P₀).coeff 7=w.x*(L-(wOf Y Z).coeff 2*w.g-(wOf Y Z).coeff 1*w.f)
    rw [coeff_sub,h,h₀,h7,hl,hh,hv,hw]
    unfold e at hx' ⊢
    linear_combination -hx'
  · change P.coeff 6=K.coeff 6+w.f*w.u-w.x*w.s at a
    change P₀.coeff 6=B.coeff 6+w.f*(2*w.t)-0*0 at a₀
    change (P-P₀).coeff 6=w.x*M.coeff 6+_
    rw [coeff_sub,a,a₀,hs]
    linear_combination d6
  · change P.coeff 5=K.coeff 5+w.g*w.u-w.x*w.r at b
    change P₀.coeff 5=B.coeff 5+w.g*(2*w.t)-0*0 at b₀
    change (P-P₀).coeff 5=w.x*M.coeff 5+_
    rw [coeff_sub,b,b₀,hr]
    linear_combination d5
  change mixed8 Y P=mixed8 Y K+(8*((lOf Y T).coeff 3-w.x*hOf Y T)-
    Y.coeff 29*w.f-Y.coeff 30*w.g)*w.u+
      5*w.x*((8*w.a-3*Y.coeff 30)*w.r+(8*w.b-3*Y.coeff 29)*w.s) at c
  change mixed8 Y P₀=mixed8 Y B+(8*(L-0*hOf Y Z)-Y.coeff 29*w.f-
    Y.coeff 30*w.g)*(2*w.t)+5*0*((8*w.a-3*Y.coeff 30)*0+(8*w.b-3*Y.coeff 29)*0) at c₀
  change mixed8 Y (P-P₀)=w.x*mixed8 Y M+(w.u-2*w.t)*
    (8*L-Y.coeff 29*w.f-Y.coeff 30*w.g)-4*w.x*(3*hOf Y Z)*w.u
  rw [hl,hh] at c
  have hh' := two_half e
  unfold mixed8 at c c₀ ⊢
  rw [coeff_sub,coeff_sub,coeff_sub]
  unfold e at c hh'
  linear_combination c-c₀+8*d3-Y.coeff 29*d6-Y.coeff 30*d5-4*w.u*hh'+
    5*(8*w.a-3*Y.coeff 30)*hr+5*(8*w.b-3*Y.coeff 29)*hs

#print axioms jetReset
#print axioms mixed8
#print axioms jetOffset
#print axioms jet_offset_raw
#print axioms jet_high_change
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

section
variable {T : Type} [Add T] [Sub T] [Mul T]

def jetRaw6 (V W L : ℕ → T) (x : T) :=
  let a := V 6-W 2
  let b := V 5-W 1
  let k := L 4-W 2*L 6
  let z := V 4-W 0-W 2*a
  let A := L 2+a*L 4+b*L 5-V 4*L 6-V 5*L 5-V 6*k
  A+x*(L 6-(V 2-a*W 0-b*W 1-W 2*z))+x*x*(V 6-(W 2+W 2))

def jetRaw5 (V W L : ℕ → T) (x : T) :=
  let a := V 6-W 2
  let b := V 5-W 1
  let k := L 4-W 2*L 6
  let z := V 4-W 0-W 2*a
  let h := V 3-V 6*W 1-V 5*W 2+(W 2+W 2)*W 1
  let B := L 1+a*L 3+b*L 4-V 3*L 6-V 4*L 5-V 5*k
  B+x*(L 5-(V 1-b*W 0-W 1*z+a*h))+x*x*(V 5-(W 1+W 1))

def jetRaw3 (V W L : ℕ → T) (x : T) :=
  let a := V 6-W 2
  let b := V 5-W 1
  let k := L 4-W 2*L 6
  let z := V 4-W 0-W 2*a
  let D := a*L 1+b*L 2-V 1*L 6-V 2*L 5-V 3*k
  let H := z*V 3+b*(L 6-(V 2-W 0*a-W 1*b))+a*(L 5-(V 1-W 0*b))
  D+x*H+x*x*((b+b)*a-V 3)

def jetEvalA (V W L : ℕ → T) (x d : T) := jetRaw6 V W L x+d*L 6
def jetEvalB (V W L : ℕ → T) (x d : T) := jetRaw5 V W L x+d*L 5
def jetEvalC (V W L : ℕ → T) (x d eighth : T) :=
  let y := V 6+V 6+V 6+W 2+W 2
  let w := V 5+V 5+V 5+W 1+W 1
  let slope := (V 6-(W 2+W 2))*L 5+(V 5-(W 1+W 1))*L 6
  jetRaw3 V W L x-eighth*(w*jetRaw6 V W L x+y*jetRaw5 V W L x+(d+d+d)*slope)

end

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

theorem jet_cubic_last {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    (shiftR3 (Y/ₘT) V U).coeff 3=2*(V.coeff 5-W.coeff 1)*(V.coeff 6-W.coeff 2)-V.coeff 3 := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let Q := Y/ₘT
  have ht : SectionOK Y w T := sectionT_ok hy w
  have hQ : Centered Q 20 := div_centered hy ht.cent (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht.cent
  have hu : Centered U 4 := wbar_top _ _
  have q := finite_centered_div_offset23 hy ht.cent (by decide) (by decide)
  change Q.coeff 18=Y.coeff 30-T.coeff 10 ∧ Q.coeff 17=Y.coeff 29-T.coeff 9 at q
  rw [ht.a,ht.b] at q
  obtain ⟨v6,v5,w2,w1,_⟩ := actual_second_H_constant hy w
  obtain ⟨u2,u1⟩ := actual_second_wbar_high hy w
  have h := second_finite_reciprocal_leading hQ hv hu w.a w.b (Y.coeff 30) (Y.coeff 29)
    q.1 q.2 v6 v5 u2 u1
  change U.coeff 2=2*Y.coeff 30-5*w.a at u2
  change U.coeff 1=2*Y.coeff 29-5*w.b at u1
  change V.coeff 6=Y.coeff 30-2*w.a at v6
  change V.coeff 5=Y.coeff 29-2*w.b at v5
  change W.coeff 2=3*w.a-Y.coeff 30 at w2
  change W.coeff 1=3*w.b-Y.coeff 29 at w1
  change (shiftR3 Q V U).coeff 3=2*(V.coeff 5-W.coeff 1)*(V.coeff 6-W.coeff 2)-V.coeff 3
  rw [h.2.2,u2,u1,v6,v5,w2,w1]
  ring

theorem jet_offset_readout {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let Z := sectionT Y {w with x:=0}
    let V := (vOf Y Z).coeff
    let W := (wOf Y Z).coeff
    let L := (lOf Y Z).coeff
    let M := jetOffset Y w
    M.coeff 6=jetRaw6 V W L w.x ∧ M.coeff 5=jetRaw5 V W L w.x ∧
    M.coeff 3=jetRaw3 V W L w.x := by
  let z := {w with x:=0}
  let Z := sectionT Y z
  have h : SectionOK Y z Z := sectionT_ok hy z
  have h11 := h.P11
  have h9 := h.P9
  rw [show z.x=0 from rfl,zero_mul] at h11
  rw [show z.x=0 from rfl,mul_zero,zero_mul] at h9
  obtain ⟨a,b,c,d⟩ := reciprocal_linear_slots hy h.cent h.L7 h11 h.P10 h9
  obtain ⟨r,s⟩ := quadratic_slots hy h.cent h.L7
  obtain ⟨l,m⟩ := pure_reciprocal_top hy h.cent
  have n := jet_cubic_last hy z
  dsimp only at n ⊢
  unfold jetOffset
  simp only [coeff_add,coeff_C_mul]
  refine ⟨?_,?_,?_⟩
  · rw [a,r,l,cubicR,jetRaw6]
    ring
  · rw [b,s,m,cubicS,jetRaw5]
    ring
  rw [c,d,n,jetRaw3]
  ring

#print axioms jetRaw6
#print axioms jetRaw5
#print axioms jetRaw3
#print axioms jetEvalA
#print axioms jetEvalB
#print axioms jetEvalC
#print axioms jet_cubic_last
#print axioms jet_offset_readout
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
