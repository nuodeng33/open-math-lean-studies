import FirstPeakFifthLowObserve
import FirstPeakFifthParity
import FirstPeakFifthForms
import FirstPeakThinUnitPsi

/-! Eliminate the independent constant from the three quotient rows before taking any limit. The coefficients are those of the original monic division. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
variable {K : Type} [Field K]
structure Quotient (c s r f k l h m a b u v p t w y z : K) : Prop where
  six : 0=a+c*(u-(s-f*r))+c^2*p+c^3*(k-l*f)
  three : 0=b-m*w+c*(v-m*y-s*l-r*(k-m))+c^2*(t-m*z)+c^3*(2*k*l-h-m*l)

variable [CharZero K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}
    {Y : K[X]} {w : RowInput K}

theorem actual_quotient (h : Model ν Y w) (g : w.g=1) (z : K) :
    let d := Thin.input Y w z
    let O := Calc.observations d z (z^2*w.c)
    let k := 3*Y.coeff 30-8*w.a
    let l := 3*Y.coeff 29-8*w.b
    let H := hOf Y (sectionT Y w)
    let m := Constant.J Y w-entry Y w
    Quotient w.x w.s w.r w.f k l H m (O 7) (O 8) (O 9) (O 10) (O 12)
      (Calc.threeAt d (Calc.last d)) (O 14) (O 13) (O 11) := by
  intro d O k l H m
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let Q := Y/ₘT
  let U := wbar V W
  let R := shiftR3 Q V U
  have dT : d.T=T := original_prefix h.center w _ _ _ _
  have uk : 3*Y.coeff 30-8*w.a=V.coeff 6-2*W.coeff 2 :=
    (Thin.UnitPhase.actual_edges h.center w).1.symm
  have ul : 3*Y.coeff 29-8*w.b=V.coeff 5-2*W.coeff 1 :=
    (Thin.UnitPhase.actual_edges h.center w).2.symm
  have ok : SectionOK Y w T := sectionT_ok h.center w
  obtain ⟨s6,s5,s3,b2,b1,_⟩ := top_three h.center ok.cent
  change R.coeff 6=V.coeff 6-2*W.coeff 2 at s6
  change R.coeff 5=V.coeff 5-2*W.coeff 1 at s5
  change R.coeff 3=2*U.coeff 1*U.coeff 2-V.coeff 3 at s3
  change U.coeff 2=V.coeff 6-W.coeff 2 at b2
  change U.coeff 1=V.coeff 5-W.coeff 1 at b1
  have row (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) :
      0=Calc.first d i+w.x*Calc.middle d i+w.x^2*Calc.last d i+w.x^3*R.coeff i+
      (L.coeff i-(if i=3 then P.coeff 11 else 0))*w.u-w.x*shiftLin w.s w.r U i := by
    rw [Calc.first,Calc.middle,Calc.last,Division.V,Division.W,dT]
    exact cubic_row h.center w h.solve i hi
  have c6 := row 6 (by decide)
  have c5 := row 5 (by decide)
  have c3 := row 3 (by decide)
  have l6 : L.coeff 6=w.f := ok.L6
  have l5 : L.coeff 5=w.g := ok.L5
  simp only [ite_eq_right (by decide : (6:ℕ)≠3),ite_eq_right (by decide : (5:ℕ)≠3),
    ite_true,shiftLin,ite_eq_right (by decide : (5:ℕ)≠6),
    ite_eq_right (by decide : (3:ℕ)≠6),ite_eq_right (by decide : (3:ℕ)≠5),
    l6,l5,g,sub_zero,one_mul,s6,s5,s3,b2,b1] at c6 c5 c3
  have md : m=L.coeff 3-W.coeff 2-W.coeff 1*w.f-P.coeff 11 := by
    change L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f-P.coeff 11=_
    rw [g,mul_one]
  have hd : H=V.coeff 3-V.coeff 6*W.coeff 1-V.coeff 5*W.coeff 2+2*W.coeff 2*W.coeff 1 := rfl
  have kd : d.k=W.coeff 2 := by rw [Division.k,Division.W,dT];rfl
  have ld : d.l=W.coeff 1 := by rw [Division.l,Division.W,dT];rfl
  constructor
  · change 0=Calc.sixAt d (Calc.first d)+w.x*(Calc.sixAt d (Calc.middle d)-(w.s-w.f*w.r))+
      w.x^2*Calc.sixAt d (Calc.last d)+w.x^3*(k-l*w.f)
    rw [Calc.sixAt,Calc.sixAt,Calc.sixAt,show d.F=w.f from rfl,
      show k=_ from uk,show l=_ from ul]
    linear_combination c6-w.f*c5
  change 0=Calc.threeAt d (Calc.first d)-m*Calc.first d 5+
    w.x*(Calc.threeAt d (Calc.middle d)-m*Calc.middle d 5-w.s*l-w.r*(k-m))+
    w.x^2*(Calc.threeAt d (Calc.last d)-m*Calc.last d 5)+w.x^3*(2*k*l-H-m*l)
  rw [Calc.threeAt,Calc.threeAt,Calc.threeAt,kd,ld,show k=_ from uk,show l=_ from ul,hd]
  linear_combination c3-(W.coeff 2+m)*c5-W.coeff 1*c6-w.u*md

#print axioms actual_quotient
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Choose the two scales directly from their upper envelopes. The provisional scale includes the unknown higher rows so the argument never presupposes their order. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {ρ u m : K}

def data (Y : K[X]) (w : RowInput K) : Fin 7 → K :=
  ![w.t⁻¹*w.r,(w.t⁻¹)^2*w.c,w.t⁻¹*w.s,3*Y.coeff 29-8*w.b,
    3*Y.coeff 30-8*w.a,entry Y w,hOf Y (sectionT Y w)]
def upper (ρ : K) (Y : K[X]) (w : RowInput K) (i : Fin 9) :=
  if h : i.val<7 then data Y w ⟨i.val,h⟩ else if i=7 then ρ else w.f
def a : Fin 9 → ℕ := ![3,3,9,3,9,9,12,1,6]
def b : Fin 7 → ℕ := ![0,0,6,0,6,6,6]
def c : Fin 7 → ℕ := ![1,1,1,1,1,1,2]
def retract (i : Fin 7) : Fin 9 := ⟨i.val,by omega⟩

structure Bounds (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) (ρ u m : K) : Prop where
  un : u≠0
  mn : m≠0
  su : A.valuation u<1
  small : A.valuation m≤A.valuation u^3
  target : A.valuation ρ≤A.valuation u
  sixth : A.valuation w.f≤A.valuation u^6
  major : ∀ i, A.valuation (data Y w i)≤A.valuation u^b i*A.valuation m^c i
  top : ∃ i, A.valuation (data Y w i)=A.valuation u^b i*A.valuation m^c i
  high : A.valuation ρ=A.valuation u ∨ A.valuation w.f=A.valuation u^6 ∨ A.valuation m=A.valuation u^3
  pick : A.valuation (data Y w 1)=A.valuation m → data Y w 1=m
  alt : A.valuation (data Y w 1)<A.valuation m →
    A.valuation (data Y w 0)=A.valuation m → data Y w 0=m

omit [CharZero K] in
theorem root_max [IsAlgClosed K] {ι : Type} [Fintype ι] (j : ι)
    (x : ι → K) (p : ι → ℕ) (hp : ∀ i, 0<p i) (n : x j≠0) :
    ∃ z : K, z≠0 ∧ (∀ i, A.valuation (x i)≤A.valuation z^p i) ∧
      ∃ i, A.valuation (x i)=A.valuation z^p i := by
  classical
  let _ : Nonempty ι := ⟨j⟩
  choose r h using fun i => IsAlgClosed.exists_pow_nat_eq (x i) (hp i)
  obtain ⟨k,_,m⟩ := Finset.exists_max_image Finset.univ (fun i => A.valuation (r i))
    Finset.univ_nonempty
  have bound (i : ι) : A.valuation (x i)≤A.valuation (r k)^p i := by
    rw [←h i,map_pow]
    exact pow_le_pow_left₀ zero_le (m _ (Finset.mem_univ _)) _
  refine ⟨r k,?_,bound,k,by rw [←h k,map_pow]⟩
  intro e
  have ne := (A.valuation.pos_iff.mpr n).trans_le (bound j)
  rw [e,map_zero,zero_pow (hp j).ne'] at ne
  exact lt_irrefl _ ne

omit [CharZero K] in
theorem choose_m [IsAlgClosed K] (A : ValuationSubring K) (x : Fin 7 → K) (n : x 0≠0) :
    ∃ m : K, m≠0 ∧ (∀ i, A.valuation (x i)≤A.valuation m^c i) ∧
    (∃ i, A.valuation (x i)=A.valuation m^c i) ∧
    (A.valuation (x 1)=A.valuation m → x 1=m) ∧
    (A.valuation (x 1)<A.valuation m → A.valuation (x 0)=A.valuation m → x 0=m) := by
  obtain ⟨k,kn,s,g⟩ := root_max (A:=A) 0 x c (by intro i;fin_cases i <;> decide) n
  let v := A.valuation
  let m := if v (x 1)=v k then x 1 else if v (x 0)=v k then x 0 else k
  have eq : v m=v k := by unfold m;split_ifs <;> first | assumption | rfl
  have mn := v.ne_zero_iff.mp (eq.trans_ne (v.ne_zero_iff.mpr kn))
  refine ⟨m,mn,?_,?_,?_,?_⟩
  · intro i
    change v (x i)≤v m^c i
    rw [eq];exact s i
  · obtain ⟨i,e⟩ := g
    exact ⟨i,by change v (x i)=v m^c i;rw [eq];exact e⟩
  · intro e
    exact (ite_eq_left (e.trans eq)).symm
  intro a b
  unfold m
  rw [ite_eq_right (a.trans_eq eq).ne,ite_eq_left (b.trans eq)]

theorem choose [IsAlgClosed K] (A : ValuationSubring K) (Y : K[X]) (w : RowInput K)
    (ρ : K) (n : data Y w 0≠0) (s : ∀ i, A.valuation (upper ρ Y w i)<1) :
    ∃ u m : K, Bounds A Y w ρ u m := by
  let v := A.valuation
  have pos (i : Fin 9) : 0<a i := by fin_cases i <;> decide
  obtain ⟨u,un,ub,i,hi⟩ := root_max (A:=A) 0 (upper ρ Y w) a pos n
  have us : v u<1 := by
    by_contra! e
    exact (s i).not_ge ((one_le_pow₀ e).trans_eq hi.symm)
  let x (j : Fin 7) := data Y w j/u^b j
  have xn : x 0≠0 := div_ne_zero n (pow_ne_zero _ un)
  obtain ⟨m,mn,mb,⟨j,hj⟩,p,l⟩ := choose_m A x xn
  have aa (k : Fin 7) : a (retract k)=b k+3*c k := by fin_cases k <;> decide
  have eq (k : Fin 7) : upper ρ Y w (retract k)=data Y w k := by
    fin_cases k <;> rfl
  have exact0 (k : Fin 7) : v (data Y w k)=v u^b k*v (x k) := by
    rw [←map_pow,←map_mul,show u^b k*x k=data Y w k from mul_div_cancel₀ _ (pow_ne_zero _ un)]
  have major (k : Fin 7) : v (data Y w k)≤v u^b k*v m^c k := by
    rw [exact0]
    exact mul_le_mul_of_nonneg_left (mb k) zero_le
  have low : v m≤v u^3 := by
    have e := ub (retract j)
    rw [eq,aa,pow_add,pow_mul,exact0,hj] at e
    by_contra! t
    have pj : c j≠0 := by fin_cases j <;> decide
    exact e.not_gt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ t zero_le pj)
      (pow_pos (v.pos_iff.mpr un) _))
  have x0 : x 0=data Y w 0 := by change _/u^0=_;rw [pow_zero,div_one]
  have x1 : x 1=data Y w 1 := by change _/u^0=_;rw [pow_zero,div_one]
  rw [x0,x1] at l
  rw [x1] at p
  have sr : v ρ≤v u^1 := ub 7
  rw [pow_one] at sr
  refine ⟨u,m,un,mn,us,low,sr,ub 8,major,⟨j,by rw [exact0,hj]⟩,?_,p,l⟩
  by_cases e : i.val<7
  · let k : Fin 7 := ⟨i.val,e⟩
    have he : i=retract k := rfl
    rw [he,eq,aa,pow_add,pow_mul] at hi
    refine Or.inr (Or.inr (low.eq_of_not_lt ?_))
    intro t
    have pk : c k≠0 := (show ∀ u : Fin 7, c u ≠ 0 by decide) k
    exact ((major k).trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ t zero_le pk)
      (pow_pos (v.pos_iff.mpr un) _))).ne hi
  rcases (show i=7 ∨ i=8 by omega) with rfl|rfl
  · exact Or.inl (by change v ρ=v u^1 at hi;rwa [pow_one] at hi)
  exact Or.inr (Or.inl hi)

#print axioms root_max
#print axioms choose_m
#print axioms choose
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
