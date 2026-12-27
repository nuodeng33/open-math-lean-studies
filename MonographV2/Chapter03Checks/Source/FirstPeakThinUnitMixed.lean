import FirstPeakThinSystem
import FirstPeakTenthQuarticMap
import SixthBranchTransform
import FirstPeakTenthQuarticEdges

/-! At zero odd amplitude all three odd observations vanish. This follows from reflection of the complete shifted prefix. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open Dilation
namespace UnitPhase
variable {R S : Type} [CommRing R] [CommRing S]

def beta (d : Division R) (z q : R) (i : ℕ) :=
  let P := pOf d.Y d.T
  level d z i-level d z 10*(d.V.coeff (i-2)-d.A*d.V.coeff i)-nine d z*d.V.coeff (i-1)+
    q*(P.coeff 8*d.V.coeff i-P.coeff i)

def mix (d : Division R) (z q : R) :=
  beta d z q 3-d.k*beta d z q 5-d.l*beta d z q 6

def signal (d : Division R) (z q : R) : Fin 4 → R :=
  ![d.N,beta d z q 6,beta d z q 5,mix d z q]

section
variable [Nontrivial R] (f : R →+* S) (d : Division R)
    (hy : Centered d.Y 32) (ht : Centered d.T 12)
include hy ht
theorem beta_map (z q : R) (i : ℕ) :
    beta (d.transport f) (f z) (f q) i=f (beta d z q i) := by
  have a : pOf (d.transport f).Y (d.transport f).T=(pOf d.Y d.T).map f :=
    (actual_p_map f ht).symm
  simp only [beta,nine,a,Division.A,Division.v f ht,level_map f d hy ht,coeff_map,
    map_add,map_sub,map_mul]

theorem signal_map (z q : R) (i : Fin 4) :
    signal (d.transport f) (f z) (f q) i=f (signal d z q i) := by
  have p : (d.transport f).P=f d.P := rfl
  have a : pOf (d.transport f).Y (d.transport f).T=(pOf d.Y d.T).map f :=
    (actual_p_map f ht).symm
  fin_cases i
  · change (d.transport f).N=f d.N
    rw [Division.N,Division.N,a,Division.v f ht,coeff_map,coeff_map,p,map_sub,map_mul]
  · exact beta_map f d hy ht z q 6
  · exact beta_map f d hy ht z q 5
  change mix (d.transport f) (f z) (f q)=f (mix d z q)
  simp only [mix,Division.k,Division.l,Division.w f hy ht,beta_map f d hy ht,
    map_mul,map_sub,coeff_map]
end

section
variable {K : Type} [Field K] [CharZero K] {Y : K[X]} {w : RowInput K} {z q : K}

theorem at_zero (hy : Centered Y 32) (hY : scale (-1) 32 Y=Y)
    (h : scaledInputs (-1) w=w) (i : Fin 4) (hi : i≠1) :
    signal (trial Y w 0) z q i=0 := by
  let d := trial Y w 0
  let V := d.V
  let W := d.W
  let P := pOf d.Y d.T
  let U := d.Y%ₘd.T
  have n : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have ok : Dilation.Good d := ⟨hy,prefix_top _ _ _⟩
  have T0 : scale (-1) 12 d.T=d.T := by
    have t := section_prefix n hy w 0
    rw [hY,h,mul_zero] at t
    exact t.symm
  have V0 : scale (-1) 8 V=V := by
    have t := (big (Y:=Y) n ok.t).1
    rw [hY,T0] at t
    exact t.symm
  have P0 : scale (-1) 20 P=P := by
    have t := (big (Y:=Y) n ok.t).2
    rw [hY,T0] at t
    exact t.symm
  have W0 : scale (-1) 4 W=W := by
    have t := (Dilation.small n hy ok.t).1
    rw [hY,T0] at t
    exact t.symm
  have L0 : scale (-1) 12 d.L=d.L := by
    have t := (Dilation.small n hy ok.t).2
    rw [hY,T0] at t
    exact t.symm
  have U0 : scale (-1) 32 U=U := by
    have t := (Dilation.division n ok.t (by decide) 20 Y).2
    rw [hY,T0] at t
    exact t.symm
  have r : d.r=0 := by
    have e := congrArg RowInput.r h
    norm_num [scaledInputs] at e
    change w.r=0
    linear_combination -e/2
  have odd (T : K[X]) (e : T.comp (-X)=T) (k : ℕ) (hk : k%2=1) : T.coeff k=0 := by
    have t := congrArg (fun p : K[X] => p.coeff k) e
    change (T.comp (-X)).coeff k=T.coeff k at t
    have p : (-1:K)^k= -1 := by
      rw [show k=1+2*(k/2) by omega,pow_add,pow_mul]
      norm_num
    rw [show (-X:K[X])=C (-1)*X by simp,comp_C_mul_X_coeff,p] at t
    linear_combination -t/2
  have vi : V.comp (-X)=V := by
    norm_num [Dilation.scale] at V0
    exact V0
  have wi : W.comp (-X)=W := by
    norm_num [Dilation.scale] at W0
    exact W0
  have pi : P.comp (-X)=P := by
    norm_num [Dilation.scale] at P0
    exact P0
  have ti : d.T.comp (-X)=d.T := by
    norm_num [Dilation.scale] at T0
    exact T0
  have li : d.L.comp (-X)=d.L := by
    norm_num [Dilation.scale] at L0
    exact L0
  have ui : U.comp (-X)=U := by
    norm_num [Dilation.scale] at U0
    exact U0

  let Q := Wide.lower d.T V W d.L P U z 1 d.s d.r
  have qi : Q.comp (-X)=Q := by
    have p0 : P.coeff 11=0 := odd P pi 11 (by decide)
    simp only [Q,Wide.lower,Wide.quad,Wide.lin,Wide.Q,Wide.E,Wide.J,Wide.B,r,p0,
      mul_zero,neg_zero,map_zero,zero_mul,add_zero,zero_comp,add_comp,sub_comp,mul_comp,
      C_comp,pow_comp,X_comp,neg_sq,vi,wi,pi,ti,li,ui]
  have lo (j : ℕ) (hj : j%2=1) : level d z j=0 := by
    change Q.coeff j-Q.coeff 8*V.coeff j=0
    rw [odd Q qi j hj,odd V vi j hj,mul_zero,sub_zero]
  have low (j : ℕ) (hj : j=3 ∨ j=5) : beta d z q j=0 := by
    have q9 : nine d z=0 := by rw [nine,lo 9 (by decide),lo 11 (by decide),mul_zero,sub_zero]
    have v0 (t : ℕ) (l : t%2=1) : d.V.coeff t=0 := odd V vi t l
    have p0 : (pOf d.Y d.T).coeff j=0 := odd P pi j (by omega)
    simp only [beta]
    rw [lo j (by omega),q9,v0 j (by omega),v0 (j-2) (by omega),p0]
    ring
  have t : d.N=0 := by
    rw [Division.N,show d.P=0 from rfl,show (pOf d.Y d.T).coeff 7=0 from odd P pi 7 (by decide),
      mul_zero,sub_zero]
  fin_cases i
  · exact t
  · exact False.elim (hi rfl)
  · exact low 5 (by decide)
  change mix d z q=0
  rw [mix,low 3 (by decide),low 5 (by decide),show d.l=0 from odd W wi 1 (by decide)]
  ring
end

#print axioms beta_map
#print axioms signal_map
#print axioms at_zero
end UnitPhase
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! At the first nonvanishing fifth direction the corrected third entry is independent of the eighth coefficient and the target amplitude. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open Dilation
namespace UnitPhase
open Tenth
variable {R : Type} [CommRing R] [Nontrivial R]
    {d : Division R}

omit [Nontrivial R] in
theorem mixed_zero (g : Rescaled.Good d)
    (xs : d.s=0) (xr : d.r=0) (a : d.A=0) (b : d.B=2*d.l)
    (f : d.F=1) (k : d.k=0) (j : d.J=0) (h : d.H=0) (p : d.P=0) (l : d.l^2=0) :
    mix d 0 0=d.V.coeff 1-d.l*d.V.coeff 4+d.G*d.V.coeff 2 := by
  obtain ⟨_,q,_⟩ := reduced_high d g.hv g.hw g.ht g.hl g.hf g.hg g.hp xr
  rw [xs,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at q
  have t : level d 0 10= -d.F := by
    rw [expanded d g.hv g.hw g.hp 10 (by decide),exactSlot,xs,xr,
      Six.coeff_window g.hw.degree.le g.hl 10 (by decide)]
    norm_num [Six.divWindow,g.hw.top,g.hf]
  have v3 : d.V.coeff 3=0 := by
    change d.V.coeff 3-d.A*d.l-d.B*d.k+2*d.k*d.l=0 at h
    rw [a,k] at h
    linear_combination h
  have l3 : d.L.coeff 3=d.l := by
    rw [Division.J,k,f] at j
    linear_combination j
  let P := pOf d.Y d.T
  have pp : P.coeff 11=0 := g.hp.trans p
  have w3 : d.W.coeff 3=0 := g.hw.prev (by decide)
  have reduce : Wide.lower d.T d.V d.W d.L P (d.Y%ₘd.T) 0 1 d.s d.r=
      -(d.W*d.L)+C (P.coeff 8)*d.W := by
    simp only [Wide.lower,Wide.quad,Wide.lin,Wide.Q,Wide.E,Wide.J,Wide.B,xs,xr,pp,
      mul_zero,zero_mul,zero_pow (by decide : 2≠0),map_zero,map_one,one_pow,
      zero_add,add_zero,sub_zero,neg_zero,neg_one_mul,map_neg,one_mul]
    ring
  have z3 : level d 0 3= -(d.W.coeff 0*d.l+d.l*d.L.coeff 2) := by
    change (Wide.lower _ _ _ _ P _ _ _ _ _).coeff 3-_*d.V.coeff 3=_
    rw [v3,mul_zero,sub_zero,reduce,coeff_add,coeff_neg,coeff_C_mul,w3,
      Six.coeff_window g.hw.degree.le g.hl 3 (by decide)]
    have w2 : d.W.coeff 2=0 := k
    norm_num [Six.divWindow,w3,w2,l3,Division.l]
  have z6 : level d 0 6= -(d.W.coeff 0+d.l*d.G+d.L.coeff 2) := by
    have v6 : d.V.coeff 6=0 := a
    change (Wide.lower _ _ _ _ P _ _ _ _ _).coeff 6-_*d.V.coeff 6=_
    rw [v6,mul_zero,sub_zero,reduce,coeff_add,coeff_neg,coeff_C_mul,
      coeff_eq_zero_above g.hw.degree.le (by decide : 4<6),
      Six.coeff_window g.hw.degree.le g.hl 6 (by decide)]
    have w2 : d.W.coeff 2=0 := k
    norm_num [Six.divWindow,w3,w2,g.hf,g.hg,f,Division.l,g.hw.top]
  have v5 : d.V.coeff 5=2*d.l := b
  rw [mix,k,zero_mul,sub_zero,beta,beta,z3,z6,q,t,v3,a,f]
  simp only [show (6:ℕ)-1=5 by decide,show (3:ℕ)-1=2 by decide,show (3:ℕ)-2=1 by decide,
    show (6:ℕ)-2=4 by decide,v5]
  linear_combination -d.G*l

open Source.Calc RatJet Direction
variable [Algebra ℚ R]

theorem leading (x : ℕ → R) (hx : x 0^(1+1)=0) (ha : x 7=0) (l : 3*x 1-8*x 2=0) :
    let d := trial (X^32+C (x 0*x 1)*X^29) (Tenth.Head.raw x) (x 0*x 6)
    3*(d.V.coeff 1-d.l*d.V.coeff 4+d.G*d.V.coeff 2)= -2*d.G + -2*d.F*d.G ∧
    d.A=0 ∧ d.k=0 := by
  let G := eps*letter 4
  let F := letter 3
  let A := letter 6
  let D := letter 2
  let σ := letter 0
  let B := letter 1
  have q := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (num 3*(slot Tenth.Head.V 1-slot Tenth.Head.W 1*slot Tenth.Head.V 4+G*slot Tenth.Head.V 2))
      ((zro-num 2)*G+(zro-num 2)*F*G+(zro-num 6)*eps*(num 3*σ-num 8*B)*D+
        eps*A*A*(num 42*σ-num 117*B)+num 30*G*A*D-num 10*G*A*A*A)=true)
  have u := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot Tenth.Head.V 6) ((zro-num 2)*A)=true)
  have k := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot Tenth.Head.W 2) (num 3*A)=true)
  simp only [G,F,A,D,σ,B,Expr.read_add,Expr.read_mul,Expr.read_sub,slot_read,
    ←Tenth.Head.v_eq x hx,←Tenth.Head.w_eq x hx,num_read,map_ofNat,eps_read,zero_read,zero_sub,
    letter_read x (by decide : 0<42),letter_read x (by decide : 1<42),
    letter_read x (by decide : 2<42),letter_read x (by decide : 3<42),
    letter_read x (by decide : 4<42),letter_read x (by decide : 6<42)] at q u k
  change (vOf (poly x Tenth.Head.Y) (poly x Tenth.Head.T)).coeff 6= -2*x 7 at u
  change (wOf (poly x Tenth.Head.Y) (poly x Tenth.Head.T)).coeff 2=3*x 7 at k
  have hh : x (6+1)=0 := ha
  have ll : 3*x (0+1)-8*x (1+1)=0 := l
  simp only [hh,ll,mul_zero,zero_mul,add_zero,sub_zero] at q
  rw [ha,mul_zero] at u k
  dsimp only
  rw [←Tenth.Head.target x hx,trial,Tenth.Head.prefix_eq x hx]
  exact ⟨q,u,k⟩

#print axioms mixed_zero
#print axioms leading
end UnitPhase
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
