import SecondPoleLinkTenEstimate
import Mathlib.Algebra.DualNumber

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

variable {K : Type} [Field K]

theorem scalar_cut_ten (p t c A B f g s r e J O L D E Q Z R S : DualNumber K)
    (hp : p.snd=0) (ht : t.snd=0) (hc : c.snd=0)
    (ha : A.snd=0) (hb : B.fst=0) (hs : s.snd=0) (hr : r.fst=0)
    (h : 0=O+t*L+t^2*(D+p*E)-c*Q+
        t^3*(Z-9*p*(A*r+B*s)-32*p^2*s*r)+
        c*t*(-8*J+16*e-6*(A*g+B*f))+2*t^2*(R*r+S*s)) :
    0=O.snd+t.fst*L.snd+t.fst^2*(D.snd+p.fst*E.snd)-c.fst*Q.snd+
        t.fst^3*(Z.snd-9*p.fst*(A.fst*r.snd+B.snd*s.fst)-32*p.fst^2*s.fst*r.snd)+
        c.fst*t.fst*(-8*J.snd+16*e.snd-6*(A.fst*g.snd+B.snd*f.fst))+
        2*t.fst^2*(R.fst*r.snd+S.snd*s.fst) := by
  have hu := congrArg TrivSqZeroExt.snd h
  simp only [pow_succ,pow_zero,one_mul,snd_zero,snd_add,snd_sub,fst_add,fst_neg,snd_neg,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    fst_mul,
    show (2:DualNumber K).fst=(2:K) from rfl,show (2:DualNumber K).snd=0 from rfl,
    show (6:DualNumber K).fst=(6:K) from rfl,show (6:DualNumber K).snd=0 from rfl,
    show (8:DualNumber K).fst=(8:K) from rfl,show (8:DualNumber K).snd=0 from rfl,
    show (9:DualNumber K).fst=(9:K) from rfl,show (9:DualNumber K).snd=0 from rfl,
    show (16:DualNumber K).fst=(16:K) from rfl,show (16:DualNumber K).snd=0 from rfl,
    show (32:DualNumber K).fst=(32:K) from rfl,show (32:DualNumber K).snd=0 from rfl,
    hp,ht,hc,ha,hb,hs,hr,zero_mul,mul_zero,zero_add,add_zero] at hu
  linear_combination hu

theorem divide_ten (t c x y f g s r e j O L D E Q Z R S : K)
    (ht : t≠0) (hc : c≠0)
    (h : 0=O+t*L+t^2*(D+t/c*E)-c*Q+
       t^3*(Z-9*(t/c)*(8*x*r+8*y*s)-32*(t/c)^2*s*r)+
       c*t*(-8*(2*j)+16*e-6*(8*x*g+8*y*f))+2*t^2*(R*r+S*s)) :
    let π := t/c
    let σ := c/t^2
    0=(π*σ)^3*O+(π*σ)^2*L+(π*σ)*(D+π*E)-(π*σ)*σ*Q+
      (Z-9*π*(8*x*r+8*y*s)-32*π^2*s*r)+
      σ*(-8*(2*j)+16*e-6*(8*x*g+8*y*f))+
      2*(π*σ)*(R*r+S*s) := by
  dsimp only
  rw [show t/c*(c/t^2)=1/t by field_simp]
  apply mul_left_cancel₀ (pow_ne_zero 3 ht)
  linear_combination (norm := (field_simp;ring)) h

#print axioms scalar_cut_ten
#print axioms divide_ten

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

variable {K : Type} [Field K]

theorem ten_base_scalar (a b e f g I G H u v w j z Q D y : DualNumber K)
    (ha : a.snd=0) (hb : b.fst=0) (hi : I.snd=0)
    (hg : G.snd=0) (hh : H.fst=0)
    (hw : w.snd=0) (hy : y.fst=0) (hf : g.fst=0)
    (hd : D=I*(-4*j+12*e-3*(a*g+b*f))-3*(a*u+b*v)+
        w*(z+3*(a*H+b*G))+G*Q+y*H*g) :
    D.snd=I.fst*(-4*j.snd+12*e.snd-3*(a.fst*g.snd+b.snd*f.fst))-
      3*(a.fst*u.snd+b.snd*v.fst)+w.fst*(z.snd+3*(a.fst*H.snd+b.snd*G.fst))+G.fst*Q.snd := by
  have h := congrArg TrivSqZeroExt.snd hd
  simp only [snd_add,snd_sub,snd_neg,fst_neg,
    show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    fst_mul,
    show (3:DualNumber K).fst=(3:K) from rfl,show (3:DualNumber K).snd=0 from rfl,
    show (4:DualNumber K).fst=(4:K) from rfl,show (4:DualNumber K).snd=0 from rfl,
    show (12:DualNumber K).fst=(12:K) from rfl,show (12:DualNumber K).snd=0 from rfl,
    ha,hb,hi,hg,hh,hw,hy,hf,mul_zero,zero_mul,zero_add,add_zero] at h
  linear_combination h

theorem ten_top_scalar (a b n y w z : DualNumber K)
    (ha : a.snd=0) (hb : b.fst=0) (hy : y.snd=0) (hw : w.fst=0)
    (h : 3*z=8*n-7*y*w-3*a*b) :
    3*z.snd=8*n.snd-7*y.fst*w.snd-3*a.fst*b.snd := by
  have ht := congrArg TrivSqZeroExt.snd h
  change 3*z.snd+0*z.fst=8*n.snd+0*n.fst-
    (7*y.fst*w.snd+(7*y.snd+0*y.fst)*w.fst)-
    (3*a.fst*b.snd+(3*a.snd+0*a.fst)*b.fst) at ht
  rw [ha,hb,hy,hw] at ht
  linear_combination ht

theorem ten_r_scalar (R f q y m X Y C G H I : DualNumber K)
    (hy : Y.fst=0) (hh : H.fst=0)
    (h : 3*R+16*f-8*q+7*y*m=tenX X Y C G H I) :
    3*R.fst+16*f.fst-8*q.fst+7*y.fst*m.fst=
      6*(2*G.fst-X.fst)*(I.fst-C.fst)+X.fst^2*(55*X.fst+120*G.fst)+
      G.fst^2*(81*X.fst+14*G.fst) := by
  have ht := congrArg TrivSqZeroExt.fst h
  simp only [tenX,fst_add,fst_sub,fst_mul,fst_pow,hy,hh] at ht
  change 3*R.fst+16*f.fst-8*q.fst+7*y.fst*m.fst=
    6*(2*G.fst-X.fst)*(I.fst-C.fst)+X.fst^2*(55*X.fst+120*G.fst)+
    G.fst^2*(81*X.fst+14*G.fst)-33*0^2-54*0*0-8*0^2 at ht
  linear_combination ht

theorem ten_s_scalar [CharZero K] (S g p w m X Y C G H I n : DualNumber K)
    (hw : w.fst=0) (hy : Y.fst=0) (hh : H.fst=0) (hn : n.fst=0)
    (h : 3*(3*S+16*g-8*p+7*w*m)=3*tenY X Y C G H I n) :
    3*S.snd+16*g.snd-8*p.snd+7*w.snd*m.fst=
      tenY X.fst Y.snd C.fst G.fst H.snd I.fst n.snd := by
  have ht := congrArg TrivSqZeroExt.snd h
  apply mul_left_cancel₀ (show (3:K)≠0 by norm_num)
  unfold tenY
  simp only [tenY,pow_two,snd_add,snd_sub,fst_add,fst_sub,
    show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    fst_mul,
    show (2:DualNumber K).fst=(2:K) from rfl,show (2:DualNumber K).snd=0 from rfl,
    show (3:DualNumber K).fst=(3:K) from rfl,show (3:DualNumber K).snd=0 from rfl,
    show (6:DualNumber K).fst=(6:K) from rfl,show (6:DualNumber K).snd=0 from rfl,
    show (7:DualNumber K).fst=(7:K) from rfl,show (7:DualNumber K).snd=0 from rfl,
    show (8:DualNumber K).fst=(8:K) from rfl,show (8:DualNumber K).snd=0 from rfl,
    show (16:DualNumber K).fst=(16:K) from rfl,show (16:DualNumber K).snd=0 from rfl,
    show (18:DualNumber K).fst=(18:K) from rfl,show (18:DualNumber K).snd=0 from rfl,
    show (27:DualNumber K).fst=(27:K) from rfl,show (27:DualNumber K).snd=0 from rfl,
    show (50:DualNumber K).fst=(50:K) from rfl,show (50:DualNumber K).snd=0 from rfl,
    show (105:DualNumber K).fst=(105:K) from rfl,show (105:DualNumber K).snd=0 from rfl,
    show (162:DualNumber K).fst=(162:K) from rfl,show (162:DualNumber K).snd=0 from rfl,
    show (198:DualNumber K).fst=(198:K) from rfl,show (198:DualNumber K).snd=0 from rfl,
    show (219:DualNumber K).fst=(219:K) from rfl,show (219:DualNumber K).snd=0 from rfl,
    show (306:DualNumber K).fst=(306:K) from rfl,show (306:DualNumber K).snd=0 from rfl,
    hw,hy,hh,hn,mul_zero,zero_mul,zero_add,add_zero] at ht
  linear_combination ht

#print axioms ten_base_scalar
#print axioms ten_top_scalar
#print axioms ten_r_scalar
#print axioms ten_s_scalar

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem ten_scalar_descent (π σ μ A B a b x y f g s r n e j c₁ c₂ O L D E Q Z R S
    X Y C G H I l₁ l₂ l₄ J N : F)
    (h3 : v 3=1) (hπ : v π≤v μ) (hσ : v σ≤v μ) (hm : v μ<1)
    (ha : 0<v A) (hb : 0<v B)
    (ha' : v μ*v a≤v A) (hb' : v μ*v b≤v B) (hb₀ : 1≤v b)
    (hx : v x≤v A) (hy : v y≤v B) (hn : v n≤v A*v B)
    (he : v μ*v e≤v A*v B) (hj : v μ*v j≤v A*v B)
    (hf : v f≤v a) (hg : v g≤v b) (hs : v s≤v a) (hr : v r≤v b)
    (hO : v O≤v a*v b) (hL : v L≤v a*v b) (hE : v E≤v a*v b) (hQ : v Q≤v a*v b)
    (hX : v X≤v a) (hX' : v X<1) (hY : v Y≤v b)
    (hG : v G≤v a) (hG' : v G<1) (hH : v H≤v b)
    (hC : v C≤1) (hI : v I≤1) (hN : v N≤1)
    (hl1 : v l₁≤v b) (hl2 : v l₂≤v a) (hl4 : v l₄≤1) (hJ : v J≤v a*v b)
    (hα : 2*G-X=8*x) (hβ : 2*H-Y=8*y)
    (hD : D=I*(-4*(2*j)+12*e-3*(8*x*g+8*y*f))-3*(8*x*l₁+8*y*l₂)+
      l₄*(Z+3*(8*x*H+8*y*G))+G*J)
    (hR : 3*R+16*f-8*c₁=6*(2*G-X)*(I-C)+X^2*(55*X+120*G)+G^2*(81*X+14*G))
    (hS : 3*S+16*g-8*c₂=tenY X Y C G H I N)
    (hZ : 3*Z=8*n-192*x*y)
    (hrow : 0=(π*σ)^3*O+(π*σ)^2*L+(π*σ)*(D+π*E)-(π*σ)*σ*Q+
      (Z-9*π*(8*x*r+8*y*s)-32*π^2*s*r)+
      σ*(-8*(2*j)+16*e-6*(8*x*g+8*y*f))+
      2*(π*σ)*(R*r+S*s)) :
    v (tenLeading π σ x y f g s r n e j c₁ c₂)<v A*v B := by
  have h8 : v (8:F)≤1 := smallNumber v 8
  have hx' : v (8*x)≤v A := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le h8).trans hx
  have hy' : v (8*y)≤v B := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le h8).trans hy
  have hz : v Z≤v A*v B := by
    rw [←one_mul (v Z),←h3,←map_mul,hZ]
    apply v.map_sub_le
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le h8).trans hn
    rw [mul_assoc,map_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le (smallNumber v 192)).trans
      (mul_le_mul hx hy zero_le zero_le)
  have hj' : v μ*v (2*j)≤v A*v B := by
    rw [map_mul,mul_left_comm]
    exact (mul_le_of_le_one_left zero_le (smallNumber v 2)).trans hj
  have hD' : v μ^2*v D<v A*v B := by
    rw [hD]
    exact ten_base_small v μ a b A B (8*x) (8*y) f g e (2*j) Z I G H l₁ l₂ l₄ J hm ha hb
      ha' hb' hx' hy' hf hg he hj' hz hI hG hG' hH hl1 hl2 hl4 hJ
  obtain ⟨hR',hS'⟩ := ten_linear_small v μ a b A B X Y C G H I N hm ha hb hb₀ ha' hb'
    hX hX' hY hG hG' hH hC hI hN (by rw [hα];exact hx') (by rw [hβ];exact hy')
  rw [←hR] at hR'
  rw [←hS] at hS'
  exact ten_remainder v π σ μ A B a b x y f g s r n e j c₁ c₂ O L D E Q Z R S
    hπ hσ hm ha hb ha' hb' hs hr hO hL hE hQ hD' hR' hS' hZ hrow

#print axioms ten_scalar_descent

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem ten_correction_bound (A B : F) (y w h e f d U V : DualNumber F)
    (hy : y.snd=0) (hw : w.fst=0) (hf : f.snd=0)
    (ha : v A≤1) (hy' : v y.fst≤v A) (hw' : v w.snd≤v B)
    (hh : v h.snd≤v A*v B) (he : v e.snd≤v A*v B)
    (hf' : v f.fst≤v A) (hd : v d.snd≤v A*v B) (hu : v U.snd≤v B) (hv : v V.fst≤v A) :
    v (y*(h-e)+f*(8*d-y*U-w*V)).snd≤v A*v B := by
  have H : (y*(h-e)+f*(8*d-y*U-w*V)).snd=
      y.fst*(h.snd-e.snd)+f.fst*(8*d.snd-y.fst*U.snd-w.snd*V.fst) := by
    simp only [snd_add,snd_sub,
      show ∀ x y : DualNumber F, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
      show (8:DualNumber F).fst=(8:F) from rfl,show (8:DualNumber F).snd=0 from rfl,
      hy,hw,hf,zero_mul,zero_add,add_zero]
  rw [H]
  apply v.map_add_le
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hy'.trans ha)).trans (v.map_sub_le hh he)
  rw [map_mul]
  refine (mul_le_of_le_one_left zero_le (hf'.trans ha)).trans ?_
  apply v.map_sub_le
  · apply v.map_sub_le
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (smallNumber v 8)).trans hd
    rw [map_mul]
    exact mul_le_mul hy' hu zero_le zero_le
  rw [map_mul,mul_comm]
  exact mul_le_mul hv hw' zero_le zero_le

theorem ten_lead_small (x y X G : F) (h4 : v 4=1) (h8 : v 8=1)
    (hx : v x<1) (hy : v y<1) (hX : 2*G-X=8*x) (hG : 3*X+2*G=y) :
    v X<1 ∧ v G<1 := by
  have h₁ : 4*X=y-8*x := by linear_combination hG-hX
  have h₂ : 8*G=y+3*(8*x) := by linear_combination hG+3*hX
  have hc : v (8*x)<1 := by rw [map_mul,h8,one_mul];exact hx
  constructor
  · have h := v.map_sub_lt hy hc
    rwa [←h₁,map_mul,h4,one_mul] at h
  have h : v (3*(8*x))<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (smallNumber v 3)).trans_lt hc
  have k := v.map_add_lt hy h
  rwa [←h₂,map_mul,h8,one_mul] at k

#print axioms ten_correction_bound
#print axioms ten_lead_small

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
