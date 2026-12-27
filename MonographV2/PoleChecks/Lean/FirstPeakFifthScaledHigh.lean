import FirstPeakFifthWindow
import FirstPeakFifthHighActual

/-! The first three normalized even labels and three odd ones. The odd labels are strictly smaller than the chosen physical denominators. -/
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
open FiniteLayer Thin.High
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K} [Algebra PencilField K]
    {Y : K[X]} {w : RowInput K} {ρ u m : K}
namespace Context
variable (h : Context A Y w ρ u m)
include h

theorem low_odd (i : Fin 31) (odd : i.val%2=1) (top : i.val≤27) :
    A.valuation (Y.coeff i.val/u^6/m)<1 := by
  let v := A.valuation
  have s := h.small.trans_lt (pow_lt_one₀ zero_le h.su (by decide))
  have k := h.oddBound.1
  have y : v (Y.coeff i.val)≤v u^6*v m^2 := by
    rw [(Thin.UnitPhase.physical_size h.hc h.labels).2.2 i,ite_eq_right (by omega)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le (h.target.trans h.su.le)
      (show 2≤29-i.val by omega)) zero_le).trans k
  rw [map_div₀,map_div₀,div_lt_one₀ (v.pos_iff.mpr h.mn),
    div_lt_iff₀ (v.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow,mul_comm (v m)]
  exact y.trans_lt (mul_lt_mul_of_pos_left
    (by rw [sq];exact mul_lt_of_lt_one_right (v.pos_iff.mpr h.mn) s)
    (pow_pos (v.pos_iff.mpr h.un) _))

theorem bounds :
    A.valuation ((3*Y.coeff 30-8*w.a)/u^6/m)≤1 ∧
    A.valuation ((3*Y.coeff 29-8*w.b)/m)≤1 ∧
    A.valuation (m/u^3)≤1 ∧ A.valuation (Y.coeff 29/m)<1 ∧
    A.valuation (hOf Y (sectionT Y w)/u^6/m)<1 := by
  let v := A.valuation
  have s := h.small.trans_lt (pow_lt_one₀ zero_le h.su (by decide))
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [map_div₀,map_div₀,div_le_one₀ (v.pos_iff.mpr h.mn),
      div_le_iff₀ (v.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow,mul_comm (v m)]
    exact h.kBound
  · rw [map_div₀,div_le_one₀ (v.pos_iff.mpr h.mn)]
    exact h.lBound
  · rw [map_div₀,div_le_one₀ (v.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow]
    exact h.small
  · rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr h.mn)]
    exact h.oddBound.2.2
  rw [map_div₀,map_div₀,div_lt_one₀ (v.pos_iff.mpr h.mn),
    div_lt_iff₀ (v.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow,mul_comm (v m)]
  have d : v (hOf Y (sectionT Y w))≤v u^6*v m^2 := h.major 6
  exact d.trans_lt (mul_lt_mul_of_pos_left
    (by rw [sq];exact mul_lt_of_lt_one_right (v.pos_iff.mpr h.mn) s)
    (pow_pos (v.pos_iff.mpr h.un) _))

def code (h : Context A Y w ρ u m) : ℕ → A
  | 0 => liftTo A u h.su.le
  | 1 => liftTo A _ h.bounds.1
  | 2 => liftTo A _ h.bounds.2.1
  | 3 => liftTo A _ h.bounds.2.2.1
  | 4 => liftTo A _ h.model.d
  | 5 => h.truncate.vec 6
  | 6 => h.truncate.vec 1
  | 7 => h.truncate.vec 3
  | 8 => h.truncate.vec 4
  | 9 => liftTo A _ h.bounds.2.2.2.1.le
  | 10 => liftTo A _ (h.low_odd 27 (by decide) (by decide)).le
  | 11 => liftTo A _ (h.low_odd 25 (by decide) (by decide)).le
  | 12 => liftTo A _ (h.low_odd 23 (by decide) (by decide)).le
  | _ => 0

theorem small_code :
    residue A (h.code 0)=0 ∧ residue A (h.code 9)=0 ∧ residue A (h.code 10)=0 ∧
      residue A (h.code 11)=0 ∧ residue A (h.code 12)=0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
  · exact h.su
  · exact h.bounds.2.2.2.1
  · exact h.low_odd 27 (by decide) (by decide)
  · exact h.low_odd 25 (by decide) (by decide)
  exact h.low_odd 23 (by decide) (by decide)

#print axioms low_odd
#print axioms bounds
#print axioms small_code
end Context
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Normalize both degree-nine polynomials exactly at the provisional scales. The same physical label combination occurs in both responses. -/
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
open Thin.High
def psiRead {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : R :=
  (algebraMap ℚ R (25/1024))*x 0^21*x 3^3*x 1*x 1*x 1*x 2+
  (algebraMap ℚ R (5/128))*x 3^2*x 2*x 2*x 2+
  (algebraMap ℚ R (1/2))*x 12+
  (algebraMap ℚ R (1/8))*x 0^9*x 3^1*x 1*x 11+
  (algebraMap ℚ R (1/8))*x 2*x 8+
  (algebraMap ℚ R (3/128))*x 0^18*x 3^2*x 1*x 1*x 10+
  (algebraMap ℚ R (45/64))*x 0^7*x 3^1*x 1*x 2*x 7+
  (algebraMap ℚ R (-5/1024))*x 0^21*x 3^3*x 1*x 1*x 1*x 9+
  (algebraMap ℚ R (-3/8))*x 8*x 9+
  (algebraMap ℚ R (-7/64))*x 0^7*x 3^1*x 1*x 7*x 9+
  (algebraMap ℚ R (-7/128))*x 3^2*x 2*x 9*x 9+
  (algebraMap ℚ R (7/64))*x 3^2*x 9*x 9*x 9+
  (algebraMap ℚ R (-75/1024))*x 0^14*x 3^2*x 1*x 1*x 2*x 6+
  (algebraMap ℚ R (-3/8))*x 0^2*x 11*x 6+
  (algebraMap ℚ R (-9/64))*x 0^11*x 3^1*x 1*x 10*x 6+
  (algebraMap ℚ R (-7/64))*x 2*x 7*x 6+
  (algebraMap ℚ R (-21/1024))*x 0^14*x 3^2*x 1*x 1*x 9*x 6+
  (algebraMap ℚ R (21/64))*x 7*x 9*x 6+
  (algebraMap ℚ R (-225/1024))*x 0^7*x 3^1*x 1*x 2*x 6*x 6+
  (algebraMap ℚ R (27/128))*x 0^4*x 10*x 6*x 6+
  (algebraMap ℚ R (133/1024))*x 0^7*x 3^1*x 1*x 9*x 6*x 6+
  (algebraMap ℚ R (35/1024))*x 2*x 6*x 6*x 6+
  (algebraMap ℚ R (-203/1024))*x 9*x 6*x 6*x 6
def secondRead {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : R :=
  (algebraMap ℚ R (-35/192))*x 0^21*x 3^3*x 1*x 1*x 1*x 2+
  (algebraMap ℚ R (-5/16))*x 3^2*x 2*x 2*x 2+
  (algebraMap ℚ R (10))*x 0^3*x 3^1*x 1*x 2*x 4+
  (algebraMap ℚ R (5/3))*x 2*x 5+
  (algebraMap ℚ R (5/3))*x 1+
  (algebraMap ℚ R (-1/3))*x 0^9*x 3^1*x 1*x 11+
  (algebraMap ℚ R (-1/3))*x 2*x 8+
  (algebraMap ℚ R (-1/12))*x 0^18*x 3^2*x 1*x 1*x 10+
  (algebraMap ℚ R (-5/2))*x 0^7*x 3^1*x 1*x 2*x 7+
  (algebraMap ℚ R (2/3))*x 0^4*x 10*x 7+
  (algebraMap ℚ R (5/128))*x 0^21*x 3^3*x 1*x 1*x 1*x 9+
  (algebraMap ℚ R (7/24))*x 0^7*x 3^1*x 1*x 7*x 9+
  (algebraMap ℚ R (7/48))*x 3^2*x 2*x 9*x 9+
  (algebraMap ℚ R (35/128))*x 0^14*x 3^2*x 1*x 1*x 2*x 6+
  (algebraMap ℚ R (5/24))*x 0^11*x 3^1*x 1*x 10*x 6+
  (algebraMap ℚ R (7/24))*x 2*x 7*x 6+
  (algebraMap ℚ R (7/96))*x 0^14*x 3^2*x 1*x 1*x 9*x 6+
  (algebraMap ℚ R (-7/12))*x 7*x 9*x 6+
  (algebraMap ℚ R (25/32))*x 0^7*x 3^1*x 1*x 2*x 6*x 6+
  (algebraMap ℚ R (-5/24))*x 0^4*x 10*x 6*x 6+
  (algebraMap ℚ R (-77/384))*x 0^7*x 3^1*x 1*x 9*x 6*x 6+
  (algebraMap ℚ R (-35/384))*x 2*x 6*x 6*x 6+
  (algebraMap ℚ R (35/192))*x 9*x 6*x 6*x 6

theorem map_inputs {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (v : ℕ → R) :
    φ (psiRead v)=psiRead (φ ∘ v) ∧ φ (secondRead v)=secondRead (φ ∘ v) := by
  simp only [psiRead,secondRead,map_add,map_mul,map_pow,φ.commutes,Function.comp_apply,and_self]

variable {K : Type} [Field K] [CharZero K]
def linearLabel (a b c : K) := (128*c-112*b*a+35*a^3)/384

theorem reductions (v : ℕ → K) (x : v 0=0) (n : v 9=0)
    (o : v 10=0) (p : v 11=0) (q : v 12=0) :
    let l := v 2
    let k := v 1
    let r := linearLabel (v 6) (v 7) (v 8)
    let t := v 3^2
    psiRead v=5*l^3*t/128+3*l*r/8 ∧
      secondRead v=5*k/3-5*l^3*t/16+5*l*v 5/3-l*r := by
  dsimp only
  constructor <;> norm_num [psiRead,secondRead,x,n,o,p,q,linearLabel] <;> ring

variable {A : ValuationSubring K} [Algebra PencilField K]
    {Y : K[X]} {w : RowInput K} {ρ u m : K}
namespace Context
variable (h : Context A Y w ρ u m)
include h

theorem scalar :
    let v := A.subtype ∘ h.code
    let k := 3*Y.coeff 30-8*w.a
    let l := 3*Y.coeff 29-8*w.b
    psiRead v=psiTerm Y k l/u^6/m ∧
      secondRead v=secondTerm Y k l w.d w.f w.g/u^6/m := by
  intro v k l
  have j : m=u^3*v 3 := (mul_div_cancel₀ m (pow_ne_zero _ h.un)).symm
  have k0 : k=u^6*m*v 1 := by
    change k=u^6*m*(k/u^6/m)
    rw [mul_assoc,mul_div_cancel₀ _ h.mn,mul_div_cancel₀ _ (pow_ne_zero _ h.un)]
  have l0 : l=m*v 2 := (mul_div_cancel₀ l h.mn).symm
  have f0 : w.f=u^6*v 5 := (mul_div_cancel₀ w.f (pow_ne_zero _ h.un)).symm
  have h0 : Y.coeff 30=u^2*v 6 := (mul_div_cancel₀ _ (pow_ne_zero _ h.un)).symm
  have h1 : Y.coeff 28=u^4*v 7 := (mul_div_cancel₀ _ (pow_ne_zero _ h.un)).symm
  have h2 : Y.coeff 26=u^6*v 8 := (mul_div_cancel₀ _ (pow_ne_zero _ h.un)).symm
  have h3 : Y.coeff 29=m*v 9 := (mul_div_cancel₀ _ h.mn).symm
  have t (a : K) : a=u^6*m*(a/u^6/m) := by
    rw [mul_assoc,mul_div_cancel₀ _ h.mn,mul_div_cancel₀ _ (pow_ne_zero _ h.un)]
  have h4 : Y.coeff 27=u^6*m*v 10 := t _
  have h5 : Y.coeff 25=u^6*m*v 11 := t _
  have h6 : Y.coeff 23=u^6*m*v 12 := t _
  have a0 : u=v 0 := rfl
  have d0 : w.d=v 4 := rfl
  constructor
  · rw [eq_div_iff h.mn,eq_div_iff (pow_ne_zero _ h.un)]
    rw [psiTerm,k0,l0,h0,h1,h2,h3,h4,h5,h6,j,psiRead,←a0]
    ring
  rw [eq_div_iff h.mn,eq_div_iff (pow_ne_zero _ h.un),secondTerm,k0,l0,
    h0,h1,h2,h3,h4,h5,h.ng,f0,d0,j,secondRead,←a0]
  ring

theorem response [CharZero (ResidueField A)] :
    let j := red A
    let d := Thin.input Y w w.t⁻¹
    let k := j ((3*Y.coeff 30-8*w.a)/u^6/m)
    let l := j ((3*Y.coeff 29-8*w.b)/m)
    let t := j (m/u^3)^2
    let f := j (w.f/u^6)
    let r := Calc.labelPart (j ∘ Calc.vector Y w u)
    reads A ((Constant.J Y w+entry Y w/2)/u^6/m) (5*l^3*t/128+3*l*r/8) ∧
    reads A (third d/u^6/m) (5*k/3-5*l^3*t/16+5*l*f/3-l*r) := by
  let _ : Algebra ℚ A := Model.ringStructure h.hc
  let φ := rat (residue A)
  let ψ := rat A.subtype
  let v := φ ∘ h.code
  obtain ⟨a,b,c,r,s⟩ := h.small_code
  obtain ⟨y,z⟩ := reductions v a b c r s
  obtain ⟨y1,z1⟩ := map_inputs φ h.code
  obtain ⟨y2,z2⟩ := map_inputs ψ h.code
  have fromK (f : A) : reads A (ψ f) (φ f) := read_scalar f
  have p := fromK (psiRead h.code)
  have q := fromK (secondRead h.code)
  let j := red A
  have residue_value (i : ℕ) : v i=j ((h.code i:K)) := (red_of _).symm
  have er : linearLabel (v 6) (v 7) (v 8)=Calc.labelPart (j ∘ Calc.vector Y w u) := by
    rw [residue_value 6,residue_value 7,residue_value 8];rfl
  have a0 := h.scalar
  change psiRead (ψ ∘ h.code)=_ ∧ secondRead (ψ ∘ h.code)=_ at a0
  rw [y1,y2,a0.1,y,er,residue_value 2,residue_value 3] at p
  rw [z1,z2,a0.2,z,er,residue_value 1,residue_value 2,residue_value 3,residue_value 5] at q
  let H := hOf Y (sectionT Y w)
  let D := Thin.input Y w w.t⁻¹
  let g := reads.of_lt h.bounds.2.2.2.2
  have d := reads.of_le h.model.d
  have u5 := (d.mul g).twice.twice.add (d.mul g)
  have u3 := Quartic.triple (d.mul g)
  have y0 : (Constant.J Y w+entry Y w/2)/u^6/m=
      psiTerm Y (3*Y.coeff 30-8*w.a) (3*Y.coeff 29-8*w.b)/u^6/m-
      3*(w.d*(H/u^6/m)) := by
    rw [←(Thin.High.actual h.model.center w).2]
    unfold H;ring
  have z0 : third D/u^6/m=
      secondTerm Y (3*Y.coeff 30-8*w.a) (3*Y.coeff 29-8*w.b) w.d w.f w.g/u^6/m-
      (2*(2*(w.d*(H/u^6/m)))+w.d*(H/u^6/m)) := by
    rw [←(actual_second h.model.center w)]
    have body : third D=third (Source.input Y (sectionT Y w) w (entry Y w)) := by
      unfold D Thin.input
      rw [trial,original_prefix h.model.center];rfl
    rw [body]
    unfold H;ring
  dsimp only
  rw [y0,z0]
  exact ⟨by simpa only [mul_zero,sub_zero] using p.sub u3,
    by simpa only [mul_zero,add_zero,sub_zero] using q.sub u5⟩

#print axioms map_inputs
#print axioms reductions
#print axioms scalar
#print axioms response
end Context
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
