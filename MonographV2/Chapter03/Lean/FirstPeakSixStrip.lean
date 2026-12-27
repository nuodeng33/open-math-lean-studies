import FirstPeakSixColumn
import FirstPeakSixMixedLift
import FirstPeakSixReciprocal
import SixthRatJetNaturality

/-! At a finite quotient the G direction vanishes. At a pole the b direction is determined by the leading odd target. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {E : Type} [Field E] [CharZero E]

local instance : Algebra ℚ (DualNumber E) := secondDualRatAlgebra _
def line (E : Type) [Field E] : DualNumber E := DualNumber.eps
def embed (E : Type) [Field E] := algebraMap E (DualNumber E)
local notation "o" => line E
local notation "j" => embed E

omit [CharZero E] in
theorem nil : (line E)^2=0 := DualNumber.eps_pow_two

omit [CharZero E] in
theorem detect (e : E) (h : line E*embed E e=0) : e=0 := by
  have v := congrArg (fun a : DualNumber E => a.snd) h
  change (DualNumber.eps*embed E e).snd=0 at v
  rw [DualNumber.snd_mul,DualNumber.fst_eps,DualNumber.snd_eps,zero_mul,one_mul,zero_add] at v
  exact v

def chartTarget (u : E) : (DualNumber E)[X] := X^32+C (o*j u)*X^29

def chartInput (w : RowInput E) : RowInput (DualNumber E) :=
  ⟨0,o*j w.b,j w.d,j w.f,o*j w.g,0,j w.t,0,j w.c,j w.s,o*j w.r⟩

def chart (u : E) (w : RowInput E) (p : E) := trial (chartTarget u) (chartInput w) (o*j p)

variable {mode : Bool} {u a p : E} {w : RowInput E}

theorem interpret (h : limit mode u w a p) (ha : w.a=0) :
    ∀ i, piece mode (chartTarget u) (chartInput w) (j a) (o*j p) i=0 := by
  have y : j ∘ single u=single (j u) := by
    funext k
    simp only [Function.comp_apply,single]
    split <;> simp
  have b : vary (dirInput w) o=chartInput w := by
    simp [vary,chartInput,dirInput,embed,mapInput,ha,rat]
  intro i
  have r := h i
  change family mode (j ∘ single u) (dirInput w) (j a) (j p) o i=0 at r
  rw [family,y,square_label,b] at r
  exact r

theorem lead (u : E) (w : RowInput E) (p : E) :
    let d := chart u w p
    d.H=0 ∧ 2*d.J= -(o*j p) ∧ 3*d.N= -2*j w.f*(o*j w.g) :=
  Lead.arbitrary o (j u) (j w.b) (j w.d) (j w.f) (j w.g) (j w.t) (j w.c) (j w.s)
    (j w.r) (j p) nil

theorem regular (h : limit false u w a p) (ha : w.a=0) (hf : w.f≠0) :
    p=0 ∧ w.g=0 ∧ Low (chart u w 0) := by
  obtain ⟨x,y,z⟩ := finite_zero.mp (interpret h ha)
  obtain ⟨h0,h1,h2⟩ := lead u w p
  change (chart u w p).N=j a*(chart u w p).J at x
  change o*j p=j a*(chart u w p).H at y
  rw [h0,mul_zero] at y
  have p0 := detect p y
  rw [y,neg_zero] at h1
  rw [x] at h2
  have g : 4*w.f*w.g=0 := by
    apply detect
    rw [map_mul,map_mul,map_ofNat]
    linear_combination 2*h2-3*(j a)*h1
  have g0 := (mul_eq_zero.mp g).resolve_left (mul_ne_zero (by norm_num) hf)
  subst p
  exact ⟨rfl,g0,z⟩

theorem polar (h : limit true u w 0 p) (ha : w.a=0) (hf : w.f≠0) :
    p=0 ∧ w.b=(3/8)*u ∧ Low (chart u w 0) := by
  have rows := interpret h ha
  rw [map_zero] at rows
  let d := chart u w p
  have e0 : d.J-0*d.N=0 := rows 0
  have e2 : d.F*d.rev 0 5-d.G*d.rev 0 6=0 := rows 2
  rw [zero_mul,sub_zero] at e0
  have l : 2*d.J= -(o*j p) := (lead u w p).2.1
  have p0 : p=0 := by apply detect;linear_combination l-2*e0
  have top : Centered (chartTarget u) 32 := by
    rw [chartTarget,←square_label]
    exact NormalB.target_top _
  obtain ⟨q,r⟩ := reversed top (chartInput w) (o*j p)
  change d.rev 0 6=_ at q
  change d.rev 0 5=_ at r
  have e29 : (chartTarget u).coeff 29=o*j u := by
    rw [chartTarget,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X_pow]
    norm_num
  have e30 : (chartTarget u).coeff 30=0 := by
    rw [chartTarget,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X_pow]
    norm_num
  rw [r,q,e29,e30] at e2
  change j w.f*(3*(o*j u)-8*(o*j w.b))-(o*j w.g)*(3*0-8*0)=0 at e2
  have b : w.f*(3*u-8*w.b)=0 := by
    apply detect
    rw [map_mul,map_sub,map_mul,map_mul,map_ofNat,map_ofNat]
    linear_combination e2
  have v := (mul_eq_zero.mp b).resolve_left hf
  subst p
  exact ⟨rfl,by linear_combination -v/8,low_of_piece rows⟩

#print axioms interpret
#print axioms regular
#print axioms polar
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Read an even row or the leading coefficient of an odd row as a scalar polynomial equation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc RatJet MultiplicationBudget.BReflection.TransferBase64
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

def jets (x : ℕ → K) (i : ℕ) := if i=0 then line K else embed K (x i)

def closed : RP → Bool
  | [] => true
  | (m,_)::t => decide (m%64=0) && closed t

omit [CharZero K] in
theorem high_key (x : ℕ → K) : ∀ n i m : ℕ, i≠0 →
    evalMKey (jets x) n i m=evalMKey (embed K ∘ x) n i m
  | 0,_,_,_ => rfl
  | n+1,i,m,hi => by
    rw [evalMKey,evalMKey,high_key x n (i+1) (m/64) (by omega),jets,ite_eq_right hi]
    rfl

theorem natural (x : ℕ → K) : ∀ p : RP, closed p=true →
    value (jets x) p=embed K (value x p)
  | [],_ => (map_zero _).symm
  | (m,c)::t,h => by
    rw [closed,Bool.and_eq_true,decide_eq_true_eq] at h
    have e : evalMKey (jets x) 43 0 m=evalMKey (embed K ∘ x) 43 0 m := by
      conv_lhs => rw [evalMKey]
      conv_rhs => rw [evalMKey]
      rw [h.1,pow_zero,pow_zero,high_key x 42 (0+1) _ one_ne_zero]
    have a := (evalR_naturality 43 (rat (embed K)) x t)
    change embed K (value x t)=value (embed K ∘ x) t at a
    have v := (natural x t h.2).trans a
    unfold Calc.value at v
    change value (jets x) ((m,c)::t)=(rat (embed K)) (evalR 43 x ((m,c)::t))
    rw [evalR_naturality,Calc.value,evalR,evalR,e,v]
    rfl

omit [CharZero K] in
theorem jets_nil (x : ℕ → K) : jets x 0^(1+1)=0 := nil

theorem even_read (x : ℕ → K) (e : Expr) (p : RP) (a : closed p=true)
    (b : Expr.agrees 1 e (.lit p)=true) (h : e.read (jets x)=0) : value x p=0 := by
  have q := (Expr.eq_of_agrees (jets x) (jets_nil x) b).symm.trans h
  change value (jets x) p=0 at q
  rw [natural _ _ a] at q
  exact (map_eq_zero_iff _ (embed K).injective).mp q

theorem odd_read (x : ℕ → K) (e : Expr) (p : RP) (a : closed p=true)
    (b : Expr.agrees 1 e (eps*Expr.lit p)=true) (h : e.read (jets x)=0) : value x p=0 := by
  have q := (Expr.eq_of_agrees (jets x) (jets_nil x) b).symm.trans h
  rw [Expr.read_mul,eps_read] at q
  change line K*value (jets x) p=0 at q
  rw [natural _ _ a] at q
  exact detect _ q

#print axioms high_key
#print axioms natural
#print axioms even_read
#print axioms odd_read
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
