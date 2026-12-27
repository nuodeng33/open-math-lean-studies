import FirstPeakThinRates
import FirstPeakThinSolution
import FirstPeakLayerApply

/-! Lift all coefficients at the chosen two scales. The scaled target order controls the formal odd label even when the fifth direction is smaller. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64 PolarLayer.Weighted
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 72000
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail IsLocalRing Source
open FiniteLayer
def pack {A : Type} [CommRing A] (w : Fin 8 → A) (j u z : A) (y : Fin 31 → A) : ℕ → A
  | 0 => 1
  | 1 => 1
  | 2 => j
  | 3 => w 2
  | 4 => w 3
  | 5 => u
  | 6 => w 6
  | 7 => w 4
  | 8 => w 0
  | 9 => w 7
  | 10 => w 1
  | 11 => z
  | 12 => 0
  | 42 => y 30
  | n => if h : n-13<31 then y ⟨n-13,h⟩ else 0

theorem pack_letters {B : Type} [CommRing B] (w : Fin 8 → B) (j u z : B)
    (y : Fin 31 → B) (a : Fin 31) (ha : a.val≠29) :
    pack w j u z y (Calc.targetIndex a.val)=y a ∧
    upperWeight (Calc.targetIndex a.val)=FiniteLayer.weight a.val ∧
    lowerWeight (Calc.targetIndex a.val)=0 ∧ Calc.targetIndex a.val≠12 := by
  fin_cases a <;> first | exact ⟨rfl,rfl,rfl,by decide⟩ | exact absurd rfl ha

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}

def coordinates (ρ : K) (Y : K[X]) (w : RowInput K) : Fin 8 → K :=
  let z := w.t⁻¹
  let O := Y.coeff 29
  ![z*w.s,z^2*w.c,3*Y.coeff 30-8*w.a,(3*O-8*w.b)/O,entry Y w/O,
    ρ,w.g/O,w.r/(w.s*O)]

structure Small (A : ValuationSubring K) (ρ : K) (Y : K[X]) (w : RowInput K) : Prop where
  model : Model A.valuation Y w
  target : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*GeometricMass.target K dst₁ i
  scale : ρ≠0
  f : w.f=1
  tn : w.t≠0
  sn : w.s≠0
  scale_eq : A.valuation (w.t⁻¹)=A.valuation (w.t⁻¹*w.s)*A.valuation ((w.t⁻¹)^2*w.c)
  vanish : ∀ i, A.valuation (coordinates ρ Y w i)<1

variable (hc : CenteredAtZero A.valuation) (h : Small A ρ Y w)
include h hc

theorem target29 :
    Y.coeff 29≠0 ∧ A.valuation (Y.coeff 29)≤A.valuation ρ^3 := by
  have eq : Y.coeff 29=ρ^3*(constants K 29*parameter K) := by
    rw [show Y.coeff 29=_ from h.target 29,GeometricMass.target,StagesB.scale,dst₁,
      show (29:Fin 31).val%2=1 by decide,pow_one]
    rfl
  rw [eq]
  constructor
  · exact mul_ne_zero (pow_ne_zero _ h.scale) (mul_ne_zero
      (A.valuation.ne_zero_iff.mp ((unit_coeff hc _).trans_ne one_ne_zero)) (parameter_ne K))
  rw [map_mul,map_pow,map_mul,unit_coeff hc,one_mul]
  exact mul_le_of_le_one_right zero_le hc.small.le

variable {u v : K} {inner : Bool} {x : Fin 8 → A}
    (rates : Scales A.valuation A.subtype (residue A) (coordinates ρ Y w) u v inner x)

omit h hc [Algebra PencilField K] in
theorem physical_x (s : Scales A.valuation A.subtype (residue A)
    (coordinates ρ Y w) u v inner x) : ρ=u^2*v*A.subtype (x 5) := by
  have e : ρ=u^2*v^1*A.subtype (x 5) := s.repr 5
  rwa [pow_one] at e

include rates
theorem code_exists :
    ∃ (j n : A) (y : Fin 31 → A), (u^2*v)^3*A.subtype j=Y.coeff 29 ∧
      (u*v)^2*A.subtype n=w.t⁻¹ ∧
      ∀ i, A.subtype (y i)=(A.subtype (x 5))^FiniteLayer.weight i.val*FiniteLayer.label K i := by
  let Z := u^2*v
  have up := A.valuation.pos_iff.mpr rates.un
  have vp := A.valuation.pos_iff.mpr rates.vn
  have zp : 0<A.valuation Z := by unfold Z;rw [map_mul,map_pow];exact mul_pos (pow_pos up _) vp
  have z0 : A.valuation ρ≤A.valuation Z := by
    rw [physical_x rates,map_mul]
    exact mul_le_of_le_one_right zero_le (A.valuation_le_one _)
  have y0 : A.valuation (Y.coeff 29)≤A.valuation Z^3 :=
    (target29 hc h).2.trans (pow_le_pow_left₀ zero_le z0 _)
  obtain ⟨j,hj⟩ := (reduction A).lifts (Y.coeff 29/Z^3) (by
    rw [map_div₀,map_pow,div_le_one₀ (pow_pos zp 3)]
    exact y0)
  have bound (i : Fin 8) (a : i.val<2) :
      A.valuation (coordinates ρ Y w i)≤A.valuation (u*v) := by
    have l : grade i=1 := by rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
    rw [rates.repr i,l,phase,ite_eq_left (by omega),pow_one,pow_one,map_mul]
    exact mul_le_of_le_one_right zero_le (A.valuation_le_one _)
  have n0 : A.valuation w.t⁻¹≤A.valuation (u*v)^2 := by
    rw [h.scale_eq,sq (A.valuation (u*v))]
    exact mul_le_mul (bound 0 (by decide)) (bound 1 (by decide)) zero_le zero_le
  obtain ⟨n,hn⟩ := (reduction A).lifts (w.t⁻¹/(u*v)^2) (by
    rw [map_div₀,map_pow,div_le_one₀ (pow_pos
      (A.valuation.pos_iff.mpr (mul_ne_zero rates.un rates.vn)) _)]
    exact n0)
  have l (i : Fin 31) : A.valuation ((A.subtype (x 5))^FiniteLayer.weight i.val*FiniteLayer.label K i)≤1 := by
    rw [map_mul,map_pow,label_bound hc,mul_one]
    exact pow_le_one₀ zero_le (A.valuation_le_one _)
  choose y hy using fun i => (reduction A).lifts _ (l i)
  refine ⟨j,n,y,?_,?_,hy⟩
  · rw [hj]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ rates.un) rates.vn))
  rw [hn,mul_div_cancel₀ _ (pow_ne_zero _ (mul_ne_zero rates.un rates.vn))]

#print axioms pack_letters
#print axioms target29
#print axioms physical_x
#print axioms code_exists
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support

/-! Read the measured labels, free odd coefficient, and reciprocal shifts back into all eleven exact equations. No leading coefficient is modified by a choice of the last reciprocal parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64 PolarLayer.Weighted
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 72000
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail IsLocalRing Source
open FiniteLayer
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}
    (hc : CenteredAtZero A.valuation) (h : Small A ρ Y w)
    {u v : K} {inner : Bool} {x : Fin 8 → A}
    (rates : Scales A.valuation A.subtype (residue A) (coordinates ρ Y w) u v inner x)
    {j n : A} {y : Fin 31 → A}
    (hj : (u^2*v)^3*A.subtype j=Y.coeff 29)
    (hn : (u*v)^2*A.subtype n=w.t⁻¹)
    (hy : ∀ i, A.subtype (y i)=(A.subtype (x 5))^FiniteLayer.weight i.val*FiniteLayer.label K i)

def words (u v : K) (x : Fin 8 → A) (j t n b : A) (y : Fin 31 → A) :=
  launch u v (A.subtype ∘ replace (pack x j t n y) b)

variable (b t : A)
omit [CharZero K] [Algebra PencilField K] in
include hj in
theorem odd_entry :
    let r := words u v x j t n b y
    r 0=u*v ∧ r 1=1 ∧ r 0^3*r 2=Y.coeff 29 := by
  let r := words u v x j t n b y
  have a : r 0=u*v := start _ _ _ (map_one _)
  have k : r 1=u^0*v^0*A.subtype 1 := rfl
  have f : r 2=u^3*v^0*A.subtype j := rfl
  change r 0=u*v ∧ r 1=1 ∧ r 0^3*r 2=Y.coeff 29
  refine ⟨a,by rw [k,pow_zero,pow_zero,map_one,one_mul,one_mul],?_⟩
  rw [a,f,←hj];ring

include hc h rates hj hy
theorem recover_label (i : Fin 31) :
    Calc.labels (words u v x j t n b y) i=Y.coeff i.val := by
  let r := words u v x j t n b y
  obtain ⟨z,a,ω⟩ : r 0=u*v ∧ r 1=1 ∧ r 0^3*r 2=Y.coeff 29 :=
    odd_entry hj b t (x:=x) (y:=y) (n:=n)
  change Calc.labels r i=_
  by_cases last : i.val=29
  · rw [Calc.labels,ite_eq_left last,ω,a,mul_one,last]
  obtain ⟨p,l,k,d⟩ := pack_letters x j t n y i last
  have e : r (Calc.targetIndex i.val)=u^FiniteLayer.weight i.val*A.subtype (y i) := by
    rw [show r=words u v x j t n b y from rfl,words,launch,advance,l,k,pow_zero,mul_one,
      Function.comp_apply,replace,ite_eq_right d,p]
  have q : r 0^FiniteLayer.weight i.val*r (Calc.targetIndex i.val)=ρ^FiniteLayer.weight i.val*FiniteLayer.label K i := by
    rw [e,z,hy,physical_x rates]
    simp only [mul_pow,←pow_mul]
    ring
  rw [Calc.labels,ite_eq_right last,ω]
  have p0 : Y.coeff 29=ρ^3*(constants K 29*parameter K) := by
    rw [show Y.coeff 29=_ from h.target 29,GeometricMass.target,StagesB.scale,dst₁,
      show (29:Fin 31).val%2=1 by decide,pow_one]
    rfl
  rw [h.target,GeometricMass.target,StagesB.scale,dst₁]
  rcases Nat.mod_two_eq_zero_or_one i.val with a0|a0
  · rw [ite_eq_left a0]
    rw [FiniteLayer.weight,ite_eq_left a0,FiniteLayer.label,ite_eq_left a0] at q
    simpa only [a0,pow_zero,mul_one] using q
  have nz : constants K 29≠0 :=
    A.valuation.ne_zero_iff.mp ((unit_coeff hc _).trans_ne one_ne_zero)
  rw [ite_eq_right (by omega)]
  rw [FiniteLayer.weight,ite_eq_right (by omega),FiniteLayer.label,ite_eq_right (by omega)] at q
  rw [q,p0,a0,pow_one,show 32-i.val=3+(29-i.val) by omega,pow_add]
  field_simp

include hn in
theorem actual_link (td : A.subtype t=w.d) : Calc.Link (words u v x j t n b y) Y w := by
  let r := words u v x j t n b y
  obtain ⟨z,a,ω⟩ : r 0=u*v ∧ r 1=1 ∧ r 0^3*r 2=Y.coeff 29 :=
    odd_entry hj b t (x:=x) (y:=y) (n:=n)
  have m : NormalB.target (Calc.labels r)=Y := by
    rw [funext (recover_label hc h rates hj hy b t (n:=n))]
    exact NormalB.centered_series h.model.center
  let O := Y.coeff 29
  change r 0^3*r 2=O at ω
  have no : O≠0 := (target29 hc h).1
  have m30 : r 0^2*r 42=Y.coeff 30 := recover_label hc h rates hj hy b t 30 (n:=n)
  have k : r 0*r 3=3*Y.coeff 30-8*w.a := by
    change r 0*(u^0*v^0*A.subtype (x 2))=_
    rw [z]
    have h0 : 3*Y.coeff 30-8*w.a=u^1*v^1*A.subtype (x 2) := rates.repr 2
    rw [h0];ring
  have l : r 0*r 4=(3*O-8*w.b)/O := by
    change r 0*(u^2*v^0*A.subtype (x 3))=_
    have h0 : (3*O-8*w.b)/O=u^3*v^1*A.subtype (x 3) := rates.repr 3
    rw [h0,z];ring
  have d : r 5=w.d := by change u^0*v^0*A.subtype t=_;rw [td];ring
  have g : O*r 6=w.g := by
    change O*(u^2*v^0*A.subtype (x 6))=_
    have h0 : w.g/O=u^2*v^0*A.subtype (x 6) := rates.repr 6
    rw [←h0,mul_div_cancel₀ _ no]
  have p0 : O*(r 0*r 7)=entry Y w := by
    have h0 : entry Y w/O=u^3*v^1*A.subtype (x 4) := rates.repr 4
    change O*(r 0*(u^2*v^0*A.subtype (x 4)))=_
    calc
      _ = O*(entry Y w/O) := by rw [h0,z];ring
      _ = _ := mul_div_cancel₀ _ no
  have sx : r 0*r 8=w.t⁻¹*w.s := by
    change r 0*(u^0*v^0*A.subtype (x 0))=_
    have h0 : w.t⁻¹*w.s=u^1*v^1*A.subtype (x 0) := rates.repr 0
    rw [h0,z];ring
  have dd : O*r 9*w.s=w.r := by
    have h0 : w.r/(w.s*O)=u^2*v^0*A.subtype (x 7) := rates.repr 7
    change O*(u^2*v^0*A.subtype (x 7))*w.s=_
    rw [←h0]
    have nw := h.sn
    field_simp
  have qc : r 0*r 10=(w.t⁻¹)^2*w.c := by
    have h0 : (w.t⁻¹)^2*w.c=u^1*v^1*A.subtype (x 1) := rates.repr 1
    change r 0*(u^0*v^0*A.subtype (x 1))=_
    rw [h0,z];ring
  have hz : r 0^2*r 11=w.t⁻¹ := by
    change r 0^2*(u^0*v^0*A.subtype n)=_
    rw [z,pow_zero,pow_zero,one_mul,one_mul,hn]
  obtain ⟨pp,zz,tt,qq,_⟩ := Calc.scalar_values r
  rw [ω] at pp tt
  rw [hz] at zz
  refine ⟨m,?_,pp.trans p0,by rw [zz,inv_mul_cancel₀ h.tn],?_,?_,h.sn,h.f⟩
  · change Calc.data r=stub w 0 0 (Calc.z.read r*w.s) (Calc.z.read r*w.r)
    rw [Calc.data_values,zz,m30,k,ω,l,a,d,sx]
    have a0 : 1/8*(3*Y.coeff 30-(3*Y.coeff 30-8*w.a))=w.a := by ring
    have b0 : O*(1/8)*(3*1-(3*O-8*w.b)/O)=w.b := by field_simp;ring
    have r0 : w.t⁻¹*w.s*(O*r 9)=w.t⁻¹*w.r := by rw [←dd];ring
    rw [a0,b0,g,r0,stub,h.f]
  · rw [qq,qc,zz]
  rw [tt,dd]

#print axioms odd_entry
#print axioms recover_label
#print axioms actual_link
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
