import FirstPeakOcticForceSign
import FirstPeakScalar
import SecondOriginalHighQuadratic

/-! The exact leading quadratic in the first quotient equation with independent lower displacements. The error for each of its two lower coefficients is measured before multiplying by the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000

open Tail
variable {K : Type} [Field K] [CharZero K] {Y0 : K[X]} {w : RowInput K} {t o : K}

def evenHead (Y : K[X]) (w : RowInput K) := w.a-3*Y.coeff 30/8
def oddHead (Y : K[X]) (w : RowInput K) := w.b-3*Y.coeff 29/8
def signal (Y : K[X]) := Y.coeff 27-7*Y.coeff 29*Y.coeff 30/8
def valueH (Y : K[X]) (w : RowInput K) := 120*evenHead Y w*oddHead Y w+signal Y
def valueC (Y : K[X]) (w : RowInput K) :=
  -20*(oddHead Y w)^3+7*oddHead Y w*(Y.coeff 29)^2/16+7*(Y.coeff 29)^3/64
def denominator (t o : K) (i : ℕ) :=
  (if i%2=0 then 1 else o/t)*t^((32-i)/2)

def word (Y : K[X]) (w : RowInput K) (t o : K) : ℕ → K
  | 0 => t
  | 1 => evenHead Y w/t
  | 2 => oddHead Y w/o
  | 3 => w.f/t
  | 4 => w.g/o
  | 5 => o/t
  | i+6 => if i<31 then Y.coeff i/denominator t o i else 0

theorem unpack (hy : Centered Y0 32) (hd : w.d=1) (tn : t≠0) (on' : o≠0) :
    let x := word Y0 w t o
    let Z := sectionT Y0 {w with x:=0}
    let W := wOf Y0 Z
    error x true=(lOf Y0 Z).coeff 3-W.coeff 2*w.g-W.coeff 1*w.f-
        (valueC Y0 w-valueH Y0 w) ∧
      error x false=(pOf Y0 Z).coeff 7-
        (2*valueC Y0 w+2*w.f*w.g/3-valueH Y0 w) := by
  let x := word Y0 w t o
  have y0 (i : Fin 31) : labels x i=Y0.coeff i.val := by
    rw [label_formula]
    have v : x (i.val+6)=Y0.coeff i.val/denominator t o i.val := by
      unfold x;rw [word,ite_eq_left i.isLt]
    rw [v]
    change denominator t o i.val*(Y0.coeff i.val/denominator t o i.val)=_
    apply mul_div_cancel₀
    unfold denominator
    split <;> simp [tn,on']
  have y1 (i : ℕ) (l : i<31) : (y i).read x=Y0.coeff i := y0 ⟨i,l⟩
  have t0 : NormalB.target (labels x)=Y0 :=
    (congrArg NormalB.target (funext y0)).trans (NormalB.centered_series hy)
  have k : ae.read x=evenHead Y0 w := by
    rw [ae,index_read _ _ _ (by decide) (by decide),pow_one]
    exact mul_div_cancel₀ _ tn
  have j : bo.read x=oddHead Y0 w := by
    rw [bo,Expr.read_mul,eta_read,index_read _ _ _ (by decide) (by decide),pow_one]
    change o/t*(t*(oddHead Y0 w/o))=_
    field_simp
  have f0 : f.read x=w.f := by
    rw [f,index_read _ _ _ (by decide) (by decide),pow_one]
    exact mul_div_cancel₀ _ tn
  have g0 : g.read x=w.g := by
    rw [g,Expr.read_mul,eta_read,index_read _ _ _ (by decide) (by decide),pow_one]
    change o/t*(t*(w.g/o))=_
    field_simp
  have a0 : a.read x=w.a := by
    rw [a,Expr.read_add,Expr.read_mul,num_read,k,y1 30 (by decide)]
    norm_num [evenHead];ring
  have b0 : b.read x=w.b := by
    rw [b,Expr.read_add,Expr.read_mul,num_read,j,y1 29 (by decide)]
    norm_num [oddHead];ring
  have h : leading.read x=valueH Y0 w := by
    simp only [leading,Expr.read_sub,Expr.read_add,Expr.read_mul,num_read,k,j,
      y1 27 (by decide),y1 29 (by decide),y1 30 (by decide)]
    norm_num [valueH,signal];ring
  have c : cubic.read x=valueC Y0 w := by
    simp only [cubic,Expr.read_add,Expr.read_mul,num_read,j,y1 29 (by decide)]
    norm_num [valueC];ring
  have dx : data x=stub w 0 0 0 0 := by
    rw [data,a0,b0,f0,g0,d,num_read,map_one,←hd]
    rfl
  let z := {w with x:=0}
  have ty : (sample x).T=sectionT Y0 z := by
    rw [sample,t0,dx]
    have a := recovers_section Y0 z
    rw [show z.x=0 from rfl,zero_mul] at a
    exact a
  have jx : (sample x).J=(lOf Y0 (sectionT Y0 z)).coeff 3-
      (wOf Y0 (sectionT Y0 z)).coeff 2*w.g-(wOf Y0 (sectionT Y0 z)).coeff 1*w.f := by
    have ny : (sample x).Y=Y0 := t0
    rw [Division.J,Division.k,Division.l,Division.W,Division.L,ny,ty]
    rw [show (sample x).G=w.g from g0,show (sample x).F=w.f from f0]
  change error x true=_ ∧ error x false=_
  have ny : (sample x).Y=Y0 := t0
  simp only [error,jx,ty,ny,Bool.false_eq_true,ite_true,ite_false,
    leadJ,leadP,Expr.read_add,Expr.read_sub,Expr.read_mul,h,c,num_read,f0,g0]
  unfold z
  constructor <;> norm_num
  ring

theorem equation (hy : Centered Y0 32) (hd : w.d=1) (tn : t≠0) (on' : o≠0)
    (hs : (secS Y0 w).coeff 7=0) :
    let x := word Y0 w t o
    valueH Y0 w*(w.x^2+6*w.x+6)=
      6*error x false+6*w.x*error x true+6*(2+w.x)*valueC Y0 w+4*w.f*w.g := by
  obtain ⟨j,r⟩ := unpack hy hd tn on'
  have h := (actual_second_high_quadratic hy w).1
  rw [hs] at h
  intro x
  have e : 120*w.a*w.b-45*(w.a*Y0.coeff 29+w.b*Y0.coeff 30)+
      16*Y0.coeff 30*Y0.coeff 29+Y0.coeff 27=valueH Y0 w := by
    unfold valueH signal oddHead evenHead
    ring
  rw [e] at h
  unfold x
  rw [j,r]
  linear_combination h

#print axioms unpack
#print axioms equation
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force

/-! Bounds for the two coefficient errors. The actual labels are retained through degree zero. Both signs of the physical grading are used. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
   {Y0 : K[X]} {w : RowInput K} {ρ t o : K}

structure Powers (A : ValuationSubring K) (Y : K[X]) (ρ : K) : Prop where
  labels : ∀ i : Fin 31, A.valuation (Y.coeff i.val)=
    if i.val%2=0 then A.valuation ρ^(32-i.val) else
      A.valuation (Y.coeff 29)*A.valuation ρ^(29-i.val)
  lower : A.valuation (signal Y)=A.valuation (Y.coeff 29)*A.valuation ρ^2
  positive : Y.coeff 29≠0
  small : A.valuation (Y.coeff 29)≤A.valuation ρ^3
  rho : A.valuation ρ<1

omit [CharZero K] in
theorem label_at (h : Powers A Y0 ρ) (ht : A.valuation ρ^2≤A.valuation t)
    (ho : A.valuation (Y0.coeff 29)≤A.valuation o) (i : Fin 31) :
    A.valuation (Y0.coeff i.val)≤A.valuation (denominator t o i.val) := by
  let v := A.valuation
  have tn : t≠0 := by
    have b : v (Y0.coeff 29)≤v t :=
      h.small.trans ((pow_le_pow_of_le_one zero_le h.rho.le (by decide : 2≤3)).trans ht)
    exact v.pos_iff.mp ((v.pos_iff.mpr h.positive).trans_le b)
  have re {a b : ℕ} (e : a=2*b) : v ρ^a≤v t^b := by
    rw [e,pow_mul]
    exact pow_le_pow_left₀ zero_le ht _
  rw [h.labels,denominator]
  split
  · rw [one_mul,map_pow]
    exact re (by omega)
  rw [show (32-i.val)/2=(29-i.val)/2+1 by omega,pow_succ',←mul_assoc,div_mul_cancel₀ _ tn,
    map_mul,map_pow]
  exact mul_le_mul ho (re (by omega)) zero_le zero_le

omit [CharZero K] in
theorem controlled (h : Powers A Y0 ρ)
    (ht : A.valuation ρ^2≤A.valuation t) (ho : A.valuation (Y0.coeff 29)≤A.valuation o)
    (a0 : A.valuation (evenHead Y0 w)≤A.valuation t)
    (b0 : A.valuation (oddHead Y0 w)≤A.valuation o)
    (f0 : A.valuation w.f≤A.valuation t) (g0 : A.valuation w.g≤A.valuation o)
    (ot : A.valuation o≤A.valuation t) (ts : A.valuation t≤1) :
    ∀ i, A.valuation (word Y0 w t o i)≤1 := by
  let v := A.valuation
  have po := (v.pos_iff.mpr h.positive).trans_le ho
  have pt := po.trans_le ot
  intro i
  match i with
  | 0 => exact ts
  | 1 => rw [word,map_div₀,div_le_one₀ pt];exact a0
  | 2 => rw [word,map_div₀,div_le_one₀ po];exact b0
  | 3 => rw [word,map_div₀,div_le_one₀ pt];exact f0
  | 4 => rw [word,map_div₀,div_le_one₀ po];exact g0
  | 5 => rw [word,map_div₀,div_le_one₀ pt];exact ot
  | i+6 =>
    rw [word]
    by_cases l : i<31
    · rw [ite_eq_left l]
      have nz : denominator t o i≠0 := by
        have tn := v.pos_iff.mp pt
        have on' := v.pos_iff.mp po
        unfold denominator
        split <;> simp [tn,on']
      rw [map_div₀,div_le_one₀ (v.pos_iff.mpr nz)]
      exact label_at h ht ho ⟨i,l⟩
    simp [l]

variable [Algebra PencilField K]

theorem remainder (hc : CenteredAtZero A.valuation) (tn : t≠0)
    (e : ∀ i, A.valuation (word Y0 w t o i)≤1) (mode : Bool) :
    A.valuation (error (word Y0 w t o) mode)≤A.valuation t^3*A.valuation o := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let x (i : ℕ) := liftTo A _ (e i)
  have up : rat A.subtype ∘ x=word Y0 w t o := rfl
  have n : x 0≠0 := fun he => tn (congrArg A.subtype he)
  obtain ⟨b,hb⟩ := double_factor x n mode
  have k := congrArg (rat A.subtype) hb
  rw [natural,up,map_mul,map_mul,map_pow] at k
  change error (word Y0 w t o) mode=t^4*(o/t)*A.subtype b at k
  rw [k,show t^4*(o/t)=t^3*o by field_simp,map_mul]
  have le : A.valuation (A.subtype b)≤1 := (A.valuation_le_one_iff _).mpr b.property
  rw [map_mul,map_pow]
  exact mul_le_of_le_one_right zero_le le

#print axioms label_at
#print axioms controlled
#print axioms remainder
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
