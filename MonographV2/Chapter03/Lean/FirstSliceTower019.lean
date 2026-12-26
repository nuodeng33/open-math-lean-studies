import FirstSliceGCD019
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! A four-dimensional algebra for a different projection.
Write y=d−15x. In the first row x occurs only through its square,
and D is independent of x. Adjoin x and then t using two monic
quadratics. Neither construction presumes separability or a field
structure on the quotient. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 28000

structure Seed (K : Type) where
  y : K
  f : K
  h : K
  v : K
  qi : K
  di : K

namespace Seed
variable {K F : Type} [CommRing K] [Field F]

section Maps
variable {R S : Type} [CommRing R] [CommRing S]
theorem key (φ : R →+* S) (z : ℕ → R) :
    ∀ n j k, φ (evalMKey z n j k)=evalMKey (φ ∘ z) n j k
  | 0,_,_ => map_one _
  | n+1,j,k => by
    rw [evalMKey,evalMKey,map_mul,map_pow,key φ z n (j+1) (k/32)]
    rfl

theorem poly (φ : R →+* S) (z : ℕ → R) (n : ℕ) :
    ∀ q : Terms, φ (evalSPoly n z q)=evalSPoly n (φ ∘ z) q
  | [] => map_zero _
  | (k,c)::q => by
    rw [evalSPoly,evalSPoly,map_add,map_mul,map_natCast,key,poly φ z n q]

theorem lift_root {a b : R} (φ : R →+* S) (x : S)
    (hx : x*x=φ a+φ b*x) :
    ∃ ψ : QuadraticAlgebra R a b →+* S,
      (∀ c, ψ (algebraMap R (QuadraticAlgebra R a b) c)=φ c) ∧
      ψ QuadraticAlgebra.omega=x := by
  let : Algebra R S := φ.toAlgebra
  have h : x*x=a • (1:S)+b • x := by
    rw [Algebra.smul_def,Algebra.smul_def,mul_one]
    exact hx
  let ψ : QuadraticAlgebra R a b →ₐ[R] S := QuadraticAlgebra.lift ⟨x,h⟩
  refine ⟨ψ.toRingHom,fun c => ψ.commutes c,?_⟩
  exact congrArg Subtype.val (QuadraticAlgebra.lift.symm_apply_apply
    (⟨x,h⟩ : {r : S // r*r=a • (1:S)+b • r}))
end Maps

variable (p : Seed K)

def square := 3*(4*p.y^2+22*p.y*p.h+11*p.f*p.v+14*p.y+25*p.h+12)
def det := 4*p.y+8*p.f+11*p.h+8*p.v+7
abbrev First := QuadraticAlgebra K p.square 0
abbrev embed : K →+* p.First := algebraMap K p.First
abbrev xx : p.First := QuadraticAlgebra.omega
def xi := p.xx*p.embed p.qi

def input : ℕ → p.First
  | 0 => p.embed p.y+15*p.xx
  | 1 => p.xx
  | 2 => p.embed p.f
  | 3 => p.embed p.h
  | 4 => p.embed p.v
  | _ => 0

def lowP (i : ℕ) := evalSPoly 5 p.input (baseTerms i)
def U₀ := -(p.lowP 3+5*(p.lowP 1+p.lowP 2))*p.embed p.di
def S₀ := (p.lowP 1+p.embed p.f*p.U₀)*p.xi
def R₀ := (p.lowP 2+p.embed p.v*p.U₀)*p.xi
def C₀ := (p.lowP 4-4*p.xx*p.S₀+2*p.S₀*p.R₀)*(7*p.xi)
def L₀ := 7*(11*p.embed p.h+4*(p.embed p.y+15*p.xx)+11*p.xx+7)
def values (t : p.First) : ℕ → p.First
  | 5 => p.U₀
  | 6 => t
  | 7 => p.S₀
  | 8 => p.R₀
  | 9 => p.C₀+p.L₀*t
  | j => p.input j

def seventh (t : p.First) := evalSPoly 10 (p.values t) (raw 7)
def constT := p.seventh 0*p.embed p.di
def linT := (p.seventh 1-p.seventh 0+p.embed p.det)*p.embed p.di
abbrev Second := QuadraticAlgebra p.First p.constT p.linT
abbrev incl : p.First →+* p.Second := algebraMap p.First p.Second
abbrev tt : p.Second := QuadraticAlgebra.omega

def output (j : ℕ) : p.Second :=
  if j=6 then p.tt else if j=9 then p.incl p.C₀+p.incl p.L₀*p.tt else p.incl (p.values 0 j)

def indices : Fin 5 → ℕ := ![5,6,8,9,10]
def residual (i : Fin 5) := evalSPoly 10 p.output (raw (indices i))
def smallIdeal := Ideal.span (Set.range p.residual)

variable (φ : p.First →+* F)
def base : Fin 5 → F := fun j => φ (p.input j.val)
def z := fromFive (p.base φ)
def affine (t : F) := line (p.z φ) (p.z φ 9) (slope (p.z φ)) t
abbrev ψ : K →+* F := φ.comp p.embed

theorem square_identity : (φ p.xx)^2 = p.ψ φ p.square := by
  rw [sq,←map_mul]
  change φ (QuadraticAlgebra.omega*QuadraticAlgebra.omega) = _
  rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  rfl

theorem eval_input (i : ℕ) (hi : i<5) : φ (p.input i)=p.z φ i := by
  interval_cases i <;> rfl

theorem eval_low (i : ℕ) : φ (p.lowP i)=low (p.z φ) i := by
  rw [lowP,poly]
  exact agree_eval (d:=5) (x:=φ ∘ p.input) (y:=p.z φ) (p.eval_input φ) _

private theorem inv_of_product {a b : F} (h : a*b=1) : a≠0 ∧ b=a⁻¹ := by
  have ha : a≠0 := by intro hz;rw [hz,zero_mul] at h;exact zero_ne_one h
  exact ⟨ha,(inv_mul_cancel_left₀ ha _).symm.trans (by rw [h,mul_one])⟩

theorem x_ok (hq : p.square*p.qi=1) : φ p.xx≠0 ∧ φ p.xi=(φ p.xx)⁻¹ := by
  apply inv_of_product
  rw [xi,map_mul,←mul_assoc,←sq,p.square_identity φ]
  change p.ψ φ p.square*p.ψ φ p.qi=1
  rw [←map_mul,hq,map_one]

variable [CharP F 31]

theorem centered_equation (y x f h v : F) :
    22*(y+15*x)*h+11*x*h+25*h+4*(y+15*x)^2+4*(y+15*x)*x+14*(y+15*x)+
      11*f*v+11*x^2+7*x+12=0 ↔
    x^2=3*(4*y^2+22*y*h+11*f*v+14*y+25*h+12) := by
  have hp : (31:F)=0 := by simpa using CharP.cast_eq_zero F 31
  constructor
  · intro e
    linear_combination -3*e+(94*x^2+33*x*h+12*x*y+21*x)*hp
  · intro e
    linear_combination 10*e+(4*y^2+22*y*h+11*f*v+14*y+25*h+12+
      31*x^2+11*x*h+4*x*y+7*x)*hp

theorem eval_E : E (p.z φ)=0 := by
  let ι := p.ψ φ
  change 22*φ (p.embed p.y+15*p.xx)*ι p.h+11*φ p.xx*ι p.h+25*ι p.h+
    4*φ (p.embed p.y+15*p.xx)^2+4*φ (p.embed p.y+15*p.xx)*φ p.xx+
    14*φ (p.embed p.y+15*p.xx)+11*ι p.f*ι p.v+11*φ p.xx^2+7*φ p.xx+12=0
  rw [map_add,map_mul,map_ofNat,centered_equation]
  have e := p.square_identity φ
  simp only [square,map_mul,map_add,map_pow,map_ofNat] at e
  exact e

theorem eval_det : p.ψ φ p.det=D (p.z φ) := by
  have hp : (31:F)=0 := by simpa using CharP.cast_eq_zero F 31
  let ι := p.ψ φ
  change ι (4*p.y+8*p.f+11*p.h+8*p.v+7)=11*ι p.h+
    4*φ (p.embed p.y+15*p.xx)+8*ι p.f+8*ι p.v+2*φ p.xx+7
  simp only [map_add,map_mul,map_ofNat]
  change 4*ι p.y+8*ι p.f+11*ι p.h+8*ι p.v+7=
    11*ι p.h+4*(ι p.y+15*φ p.xx)+8*ι p.f+8*ι p.v+2*φ p.xx+7
  linear_combination -(2*φ p.xx)*hp

theorem det_ok (h : p.det*p.di=1) :
    D (p.z φ)≠0 ∧ φ (p.embed p.di)=(D (p.z φ))⁻¹ := by
  apply inv_of_product
  rw [←p.eval_det φ]
  change p.ψ φ p.det*p.ψ φ p.di=1
  rw [←map_mul,h,map_one]

theorem eval_U (hd : p.det*p.di=1) : φ p.U₀=U (p.z φ) := by
  have hi := (p.det_ok φ hd).2
  simp only [U₀,map_mul,map_add,map_neg,map_ofNat,eval_low,hi,U,B,div_eq_mul_inv]

theorem eval_S (hq : p.square*p.qi=1) (hd : p.det*p.di=1) : φ p.S₀=S (p.z φ) (U (p.z φ)) := by
  rw [S₀,map_mul,map_add,map_mul,p.eval_low φ,p.eval_U φ hd,(p.x_ok φ hq).2,S,div_eq_mul_inv]
  rfl

theorem eval_R (hq : p.square*p.qi=1) (hd : p.det*p.di=1) : φ p.R₀=R (p.z φ) (U (p.z φ)) := by
  rw [R₀,map_mul,map_add,map_mul,p.eval_low φ,p.eval_U φ hd,(p.x_ok φ hq).2,R,div_eq_mul_inv]
  rfl

theorem eval_C (hq : p.square*p.qi=1) (hd : p.det*p.di=1) : φ p.C₀=p.z φ 9 := by
  let z₀ := p.z φ
  have hp : (31:F)=0 := by simpa using CharP.cast_eq_zero F 31
  have h₉ : (9:F)⁻¹=7 := by
    have h : (9:F)*7=1 := by linear_combination 2*hp
    have hx : (9:F)≠0 := by intro h₀;rw [h₀,zero_mul] at h;exact zero_ne_one h
    calc
      (9:F)⁻¹ = (9:F)⁻¹*(9*7) := by rw [h,mul_one]
      _ = 7 := inv_mul_cancel_left₀ hx _
  have ht : z₀ 6=0 := rfl
  have hv : z₀ 9=J z₀ (U z₀) := (fromFive_values (p.base φ)).2.2.2
  simp only [C₀,map_add,map_mul,map_ofNat,map_sub,p.eval_low φ,p.eval_S φ hq hd,p.eval_R φ hq hd,
    (p.x_ok φ hq).2]
  change (low z₀ 4-4*z₀ 1*S z₀ (U z₀)+2*S z₀ (U z₀)*R z₀ (U z₀))*
    (7*(z₀ 1)⁻¹)=z₀ 9
  rw [hv,J,C,ht,div_eq_mul_inv,mul_inv_rev,h₉]
  ring

omit [CharP F 31] in
theorem eval_L : φ p.L₀=slope (p.z φ) := by
  simp only [L₀,map_mul,map_add,map_ofNat]
  unfold slope A
  change _=7*(11*φ (p.embed p.h)+4*φ (p.embed p.y+15*p.xx)+11*φ p.xx+7)
  rw [map_add,map_mul,map_ofNat]

theorem eval_values (hq : p.square*p.qi=1) (hd : p.det*p.di=1) (w : p.First) (i : ℕ) (hi : i<10) :
    φ (p.values w i)=p.affine φ (φ w) i := by
  obtain ⟨hu,hs,hr,_⟩ := fromFive_values (p.base φ)
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (p.eval_U φ hd).trans hu.symm
  · rfl
  · exact (p.eval_S φ hq hd).trans hs.symm
  · exact (p.eval_R φ hq hd).trans hr.symm
  · change φ (p.C₀+p.L₀*w)=p.z φ 9+slope (p.z φ)*φ w
    rw [map_add,map_mul,p.eval_C φ hq hd,p.eval_L φ]

theorem eval_seventh (hq : p.square*p.qi=1) (hd : p.det*p.di=1) (w : p.First) :
    φ (p.seventh w)=row (p.affine φ (φ w)) 7 := by
  rw [seventh,poly]
  exact agree_eval (d:=10) (x:=φ ∘ p.values w) (y:=p.affine φ (φ w))
    (p.eval_values φ hq hd w) _

theorem quadratic (hq : p.square*p.qi=1) (hd : p.det*p.di=1) (w : F) :
    row (p.affine φ w) 7=0 ↔ w*w=φ p.constT+φ p.linT*w := by
  let q : F → F := fun r => row (p.affine φ r) 7
  have hq' : Quad q (D (p.z φ)) := line7 _ _ _
  obtain ⟨hn,he⟩ := p.det_ok φ hd
  have h₀ : φ p.constT=q 0*(D (p.z φ))⁻¹ := by
    rw [constT,map_mul,he,p.eval_seventh φ hq hd,map_zero]
  have h₁ : φ p.linT=linearQ q (D (p.z φ))*(D (p.z φ))⁻¹ := by
    rw [linT,map_mul,he,map_add,map_sub,p.eval_seventh φ hq hd,p.eval_seventh φ hq hd,
      map_zero,map_one,show φ (p.embed p.det)=_ from p.eval_det φ]
    rfl
  change q w=0 ↔ _
  rw [quad_form hq' w,h₀,h₁]
  field_simp
  constructor <;> intro e <;> linear_combination -e

omit [CharP F 31] in
theorem restrict_output (τ : p.Second →+* F) (h : ∀ r, τ (p.incl r)=φ r)
    (i : ℕ) :
    τ (p.output i)=if i=6 then τ p.tt else if i=9 then φ p.C₀+φ p.L₀*τ p.tt else
      φ (p.values 0 i) := by
  unfold output
  split_ifs <;> simp only [map_add,map_mul,h]

theorem eval_output (hq : p.square*p.qi=1) (hd : p.det*p.di=1) (τ : p.Second →+* F)
    (h : ∀ r, τ (p.incl r)=φ r) (i : ℕ) (hi : i<10) :
    τ (p.output i)=p.affine φ (τ p.tt) i := by
  rw [p.restrict_output φ τ h]
  split_ifs with h₆ h₉
  · subst i
    rfl
  · subst i
    rw [p.eval_C φ hq hd,p.eval_L φ]
    rfl
  · rw [p.eval_values φ hq hd 0 i hi]
    simp only [affine,line,ite_eq_right h₆,ite_eq_right h₉]

theorem eval_residual (hq : p.square*p.qi=1) (hd : p.det*p.di=1) (τ : p.Second →+* F)
    (h : ∀ r, τ (p.incl r)=φ r) (i : Fin 5) :
    τ (p.residual i)=row (p.affine φ (τ p.tt)) (indices i) := by
  rw [residual,poly]
  exact agree_eval (d:=10) (x:=τ ∘ p.output) (y:=p.affine φ (τ p.tt))
    (p.eval_output φ hq hd τ h) _

#print axioms lift_root
#print axioms square_identity
#print axioms centered_equation
#print axioms eval_det
#print axioms quadratic
#print axioms eval_residual
end Seed
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut
