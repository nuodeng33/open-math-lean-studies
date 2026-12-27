import SecondPoleLinkColumnSlots
import SecondOriginalTerminalLabels
import Mathlib.Tactic.LinearCombination

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist.Terminal
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {E : Type} [Field E] [CharZero E]

def shiftCubic (m i j y q k z d : E) :=
  y/24*(-16*m^3+32*m*i+16*m^2*d-16*i*d-24*m*d^2+40*d^3-16*j)+
  2*m^2*q/3-2*q*i/3-m*k+k*d-q*d^2+z

/-- At the quadratic displacement the condition 3a=y, in place of
the vanishing of the shifted a-coordinate, leaves a cubic in d. -/
theorem shift_polynomial (m i j y q k z d v u I G P a x t s l : E)
    (hm : -2*d+m-v=0)
    (hi : -d*d-2*d*v+i-u=0)
    (hj : -d*d*v-2*d*u-P+j=0)
    (hd : -I+d-v=0)
    (hx : -2*a-x+y=0)
    (hg : -G+a-x=0)
    (hq : -2*a*d-2*a*v-2*d*x+q-2*s-t=0)
    (hs : -G*v-I*x+s-t=0)
    (hk : -2*a*d*v-d*d*x-2*a*u-2*d*s-2*d*t-2*s*v+k-2*l=0)
    (hz : -2*a*d*u-d*d*t-2*d*s*v-P*a-P*x-2*d*l-2*l*v-2*s*u+z=0)
    (ha : 3*a-y=0)
    : shiftCubic m i j y q k z d=0 := by
  unfold shiftCubic
  linear_combination
    ((24)/24)*hz +
    ((-24*d-24*v)/24)*hk +
    ((24*d*d+32*d*v+16*v*v-16*u)/24)*hq +
    ((16*d*v-16*v*v+16*u)/24)*hs +
    ((-16*d*v*x+16*v*v*x-16*u*x)/24)*hd +
    ((-16*d*v*v+16*v*v*v-16*u*v)/24)*hg +
    ((-24*d*d*d-56*d*d*v+16*d*v*v-32*v*v*v+16*d*u+32*u*v-24*P)/24)*hx +
    ((24*a-24*y)/24)*hj +
    ((-48*a*d+64*d*y+32*v*y-16*q)/24)*hi +
    ((504*a*d*d-288*a*d*m-192*a*d*v+48*a*m*m+48*a*m*v+48*a*v*v-224*d*d*y+80*d*m*y+16*d*v*y-32*m*m*y-32*m*v*y-32*v*v*y+32*d*q+32*i*y+16*m*q+16*q*v-24*k)/24)*hm +
    ((120*d*d*d-135*d*d*m+48*d*m*m-6*m*m*m+6*d*i-3*j)/9)*ha

/-- Four entries retained by the low shifted equations. The recurrence
uses only the original unscaled residue labels and the physical d. -/
def dispSlots (m i j y q k y16 y13 d : E) : E×E×E×E :=
  let v := m-2*d
  let u := i-d*d-2*d*v
  let I := d-v
  let P := j-d*d*v-2*d*u
  let a := y/3
  let t := q/3-2*a*d
  let s := t+I*a
  let l := (k-2*a*d*v-d*d*a-2*a*u-2*d*s-2*d*t-2*s*v)/2
  let P4 := y16-d*P-d^2*u
  let P1 := y13-d*a*P-a*P4-s*P-2*d*l*v-(2*l+2*d*s)*u
  let L4 := -(u+v*I)
  let L1 := l-t*I
  (-P4+v*P,-2*L4,-P1+t*P,-2*L1)

theorem shift_column_read (m i j y q k z d v u I G P a x t s l y16 y13 P4 P1 L4 L1 : E)
    (hm : -2*d+m-v=0)
    (hi : -d*d-2*d*v+i-u=0)
    (hj : -d*d*v-2*d*u-P+j=0)
    (hd : -I+d-v=0)
    (hx : -2*a-x+y=0)
    (hg : -G+a-x=0)
    (hq : -2*a*d-2*a*v-2*d*x+q-2*s-t=0)
    (hs : -G*v-I*x+s-t=0)
    (hk : -2*a*d*v-d*d*x-2*a*u-2*d*s-2*d*t-2*s*v+k-2*l=0)
    (hz : -2*a*d*u-d*d*t-2*d*s*v-P*a-P*x-2*d*l-2*l*v-2*s*u+z=0)
    (ha : 3*a-y=0)
    (h16 : y16=P4+d*P+d^2*u)
    (h13 : y13=P1+d*x*P+a*P4+s*P+2*d*l*v+(2*l+2*d*s)*u)
    (h4 : 0=L4+u+v*I)
    (h1 : l=L1+u*G+t*I) :
    shiftCubic m i j y q k z d=0 ∧
      (-P4+v*P,-2*L4,-P1+t*P,-2*L1)=dispSlots m i j y q k y16 y13 d := by
  refine ⟨shift_polynomial m i j y q k z d v u I G P a x t s l hm hi hj hd hx hg hq hs hk hz ha,?_⟩
  have hx' : x=a := by linear_combination -hx-ha
  have hG : G=0 := by linear_combination hx+ha-hg
  have hI : I=d-v := by linear_combination -hd
  rw [hG,hI,hx'] at hs
  have hs' : s=t+(d-v)*a := by linear_combination hs
  rw [hs',hx'] at hq
  have ht : t=q/3-2*a*d := by linear_combination -hq/3
  have hl : l=(k-2*a*d*v-d*d*x-2*a*u-2*d*s-2*d*t-2*s*v)/2 := by linear_combination -hk/2
  have hP : P=j-d*d*v-2*d*u := by linear_combination -hj
  have hu : u=i-d*d-2*d*v := by linear_combination -hi
  have hv : v=m-2*d := by linear_combination -hm
  have hA : a=y/3 := by linear_combination ha/3
  have hP4 : P4=y16-d*P-d^2*u := by linear_combination -h16
  have hP1 : P1=y13-d*x*P-a*P4-s*P-2*d*l*v-(2*l+2*d*s)*u := by linear_combination -h13
  have hL4 : L4= -(u+v*I) := by linear_combination -h4
  rw [hG] at h1
  have hL1 : L1=l-t*I := by linear_combination -h1
  rw [hP1,hP4,hL4,hL1,hl,hs',ht,hI,hP,hx',hu,hv,hA]
  rfl

#print axioms dispSlots
#print axioms shift_column_read

#print axioms shiftCubic
#print axioms shift_polynomial

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Column
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

variable {R E : Type} [CommRing R] [Nontrivial R] [Field E] [CharZero E]
  {g : Grade R} (p : Column R E g)

/-- The shift cubic is obtained solely by reading four compressed
coefficient pairs of Y and the actual monic divisions. -/
theorem projected_shift_cubic {Y T : R[X]} (hY : Centered Y 32) (ht : Centered T 12)
    (hT : g.Good T) (hO : g.Good (Y%ₘT))
    (hV : g.Good (vOf Y T)) (hP : g.Good (pOf Y T))
    (hW : g.Good (wOf Y T)) (hL : g.Good (lOf Y T))
    (hzero : T.coeff 0=0) (hfour : T.coeff 4=0)
    (hl : p.d (lOf Y T) 1=0) (h2 : p.d (pOf Y T) 2=0)
    (h0 : p.d (pOf Y T) 1=p.d (vOf Y T) 1*p.b (pOf Y T) 2) (ha : 3*p.d T 2-p.d Y 7=0) :
    let m := p.b Y 7
    let i := p.b Y 6
    let j := p.b Y 5
    let y := p.d Y 7
    let q := p.d Y 6
    let k := p.d Y 5
    let z := p.d Y 4
    let t := p.b T 2
    let V := vOf Y T
    let P := pOf Y T
    let L := lOf Y T
    shiftCubic m i j y q k z t=0 ∧
      (-p.b P 1+p.b V 1*p.b P 2,-2*p.b L 1,-p.d P 0+p.d V 0*p.b P 2,-2*p.d L 0)=
        dispSlots m i j y q k (p.b Y 4) (p.d Y 3) t := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let F := T*T
  let O := Y%ₘT
  change g.Good V at hV
  change g.Good P at hP
  change g.Good W at hW
  change g.Good O at hO
  have hv : Centered V 8 := v_top hY ht
  have hf : Centered F 24 := ht.mul ht
  have hp : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ht)
  have ho : O.natDegree≤11 := Nat.le_of_lt_succ (rem_bound ht.monic ht.degree (by decide))
  have bT₀ : p.b T 0=0 := by change p.fst (T.coeff 0)=0;rw [hzero,p.fst_zero]
  have bT₁ : p.b T 1=0 := by change p.fst (T.coeff 4)=0;rw [hfour,p.fst_zero]
  have bT₃ : p.b T 3=1 := by change p.fst (T.coeff 12)=1;rw [ht.top,p.fst_one]
  have bV₂ : p.b V 2=1 := by change p.fst (V.coeff 8)=1;rw [hv.top,p.fst_one]
  have bF₆ : p.b F 6=1 := by change p.fst (F.coeff 24)=1;rw [hf.top,p.fst_one]
  have bT (n : ℕ) (hn : 3<n) : p.b T n=0 := p.b_above ht.degree.le _ (by omega)
  have dT (n : ℕ) (hn : 2<n) : p.d T n=0 := p.d_above ht.degree.le _ (by omega)
  have bV (n : ℕ) (hn : 2<n) : p.b V n=0 := p.b_above hv.degree.le _ (by omega)
  have dV (n : ℕ) (hn : 1<n) : p.d V n=0 := p.d_above hv.degree.le _ (by omega)
  have bP (n : ℕ) (hn : 2<n) : p.b P n=0 := p.b_above hp _ (by omega)
  have dP (n : ℕ) (hn : 2<n) : p.d P n=0 := p.d_above hp _ (by omega)
  have bF (n : ℕ) (hn : 6<n) : p.b F n=0 := p.b_above hf.degree.le _ (by omega)
  have dF (n : ℕ) (hn : 5<n) : p.d F n=0 := p.d_above hf.degree.le _ (by omega)
  have hfg : g.Good F := g.good_mul hT hT
  have he : Y=O+T*P+F*V := (v_decompose Y T).symm
  have hYb (n : ℕ) (hn : 3≤n) : p.b Y n=p.b (T*P) n+p.b (F*V) n := by
    have hh := g.good_mul hT hP
    rw [he,p.b_add (g.good_add hO hh) (g.good_mul hfg hV),p.b_add hO hh,
        p.b_above ho _ (by omega),zero_add]
  have hYd (n : ℕ) (hn : 3≤n) : p.d Y n=p.d (T*P) n+p.d (F*V) n := by
    have hh := g.good_mul hT hP
    rw [he,p.d_add (g.good_add hO hh) (g.good_mul hfg hV),p.d_add hO hh,
        p.d_above ho _ (by omega),zero_add]
  let D := p.b T 2
  let A := p.d T 2
  let S := p.d T 1
  let U := p.d T 0
  have bW₁ : p.b W 1=1 := by change p.fst (W.coeff 4)=1;rw [(w_top hY ht).top,p.fst_one]
  have b0 : p.b F 0=0 := by
    rw [show F=T*T from rfl,p.b_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀]
  have b1 : p.b F 1=0 := by
    rw [show F=T*T from rfl,p.b_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁]
  have b2 : p.b F 2=0 := by
    rw [show F=T*T from rfl,p.b_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁]
  have d0 : p.d F 0=0 := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀]
  have d1 : p.d F 1=0 := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁]
  have b3 : p.b F 3=0 := by
    rw [show F=T*T from rfl,p.b_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁]
  have b4 : p.b F 4=D^2 := by
    rw [show F=T*T from rfl,p.b_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,D,pow_two]
  have b5 : p.b F 5=2*D := by
    rw [show F=T*T from rfl,p.b_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,bT₃,D]
    ring
  have d2 : p.d F 2=2*D*U := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,D,U]
    ring
  have d3 : p.d F 3=2*U+2*D*S := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,bT₃,D,U,S]
    ring
  have d4 : p.d F 4=2*S+2*D*A := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,bT₃,bT,D,S,A]
    ring
  have d5 : p.d F 5=2*A := by
    rw [show F=T*T from rfl,p.d_mul hT hT]
    norm_num [Finset.sum_range_succ,bT₀,bT₁,bT₃,bT,dT,A]
    ring
  obtain ⟨hD,hG,hS⟩ := p.pure_W_entries hY ht hV hW hL hl
  have hR : p.d P 1=p.d V 1*p.b P 2 := h0
  change p.d P 2=0 at h2
  refine shift_column_read (p.b Y 7) (p.b Y 6) (p.b Y 5) (p.d Y 7) (p.d Y 6)
    (p.d Y 5) (p.d Y 4) D (p.b V 1) (p.b V 0) (p.b W 0) (p.d W 0) (p.b P 2)
    A (p.d V 1) (p.d V 0) S U (p.b Y 4) (p.d Y 3) (p.b P 1) (p.d P 0)
    (p.b (lOf Y T) 1) (p.d (lOf Y T) 0) ?_ ?_ ?_ hD ?_ hG ?_ hS ?_ ?_ ha ?_ ?_ ?_ ?_
  · rw [hYb 7 (by decide),p.b_mul hT hP,p.b_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5]
  · rw [hYb 6 (by decide),p.b_mul hT hP,p.b_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5]
    ring
  · rw [hYb 5 (by decide),p.b_mul hT hP,p.b_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5]
    ring
  · rw [hYd 7 (by decide),p.d_mul hT hP,p.d_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5,
      dT,dV,dP,dF,d2,d3,d4,d5,hR,h2]
    ring
  · rw [hYd 6 (by decide),p.d_mul hT hP,p.d_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5,
      dT,dV,dP,dF,d2,d3,d4,d5,hR,h2]
    ring
  · rw [hYd 5 (by decide),p.d_mul hT hP,p.d_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5,
      dT,dV,dP,dF,d2,d3,d4,d5,hR,h2]
    ring
  · rw [hYd 4 (by decide),p.d_mul hT hP,p.d_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,bF,bF₆,b3,b4,b5,
      dT,dV,dP,dF,d2,d3,d4,d5,hR,h2]
    ring

  · rw [hYb 4 (by decide),p.b_mul hT hP,p.b_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,b3,b4,b0,b1,b2]
    ring
  · rw [hYd 3 (by decide),p.d_mul hT hP,p.d_mul hfg hV]
    norm_num [Finset.sum_range_succ,D,A,S,U,bT,bT₀,bT₁,bT₃,bV,bV₂,bP,b0,b1,b2,b3,
      dT,dV,dP,dF,d0,d1,d2,d3,hR,h2]
    ring
  · have h := p.b_add hL (g.good_mul hV hW) 1
    rw [show lOf Y T+vOf Y T*W=T from modByMonic_add_div T (vOf Y T),bT₁,p.b_mul hV hW] at h
    norm_num [Finset.sum_range_succ,bW₁] at h
    linear_combination h
  · have h := p.d_add hL (g.good_mul hV hW) 0
    rw [show lOf Y T+vOf Y T*W=T from modByMonic_add_div T (vOf Y T),p.d_mul hV hW] at h
    norm_num [Finset.sum_range_succ] at h
    unfold U
    linear_combination h

#print axioms projected_shift_cubic
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Column



