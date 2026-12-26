import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Roots

/-! The coefficients below are the free-row coordinates and the auxiliary
coefficient P₁₁. Retaining both P₁₁ and u makes the transformation
invertible before using P₁₁=αh or solving the other quotient at degree six.
The scalar h in this file is the product τ·v₂₉. -/
namespace MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

@[ext] structure Raw (E : Type) where
  a : E
  b : E
  d : E
  F : E
  G : E
  alpha : E
  t : E
  u : E
  c : E
  s : E
  r : E
  P : E

@[ext] structure Normal (E : Type) where
  a : E
  b : E
  d : E
  V : E
  e : E
  t : E
  u : E
  c : E
  s : E
  r : E
  p : E
  w : E

variable {E : Type} [Field E]
def normalize (h Z : E) (x : Raw E) : Normal E :=
  ⟨Z*x.a,x.b/(Z^2*x.G),Z^2*x.d,Z^7*x.G^2,(Z^2*x.alpha)⁻¹,Z^4*x.t,
   Z^4*x.u,Z^6*x.c-2/27,Z^5*x.s,Z^2*x.r/x.G,Z*x.P/x.G,h/(Z^2*x.G)⟩

def recover (h Z : E) (y : Normal E) : Raw E :=
  let G := h/(Z^2*y.w)
  ⟨y.a/Z,y.b*Z^2*G,y.d/Z^2,(Z^3)⁻¹,G,(Z^2*y.e)⁻¹,y.t/Z^4,
   y.u/Z^4,(y.c+2/27)/Z^6,y.s/Z^5,y.r*G/Z^2,y.p*G/Z⟩

theorem recover_normalize (h Z : E) (x : Raw E) (hh : h≠0)
    (hZ : Z≠0) (hG : x.G≠0) (hF : Z^3*x.F=1) :
    recover h Z (normalize h Z x) = x := by
  have f : (Z^3)⁻¹ = x.F := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hZ)
    rw [hF,mul_inv_cancel₀ (pow_ne_zero 3 hZ)]
  have e : h/(Z^2*(h/(Z^2*x.G)))=x.G := by field_simp
  have a : (Z^2*(Z^2*x.alpha)⁻¹)⁻¹=x.alpha := by
    simp only [mul_inv_rev,inv_inv]
    field_simp
  ext <;> simp only [recover,normalize,e,a,f]
  all_goals field_simp
  ring

def Rel (h Z : E) (y : Normal E) := h^2*Z^3=y.w^2*y.V

theorem relation (h Z : E) (x : Raw E) (hZ : Z≠0) (hG : x.G≠0) :
    Rel h Z (normalize h Z x) := by
  simp only [Rel,normalize]
  field_simp

theorem normalize_recover (h Z : E) (y : Normal E) (hh : h≠0)
    (hZ : Z≠0) (hw : y.w≠0) (hrel : Rel h Z y) :
    normalize h Z (recover h Z y) = y := by
  have g : h/(Z^2*y.w)≠0 := div_ne_zero hh (mul_ne_zero (pow_ne_zero _ hZ) hw)
  have w : h/(Z^2*(h/(Z^2*y.w)))=y.w := by field_simp
  have e : (Z^2*(Z^2*y.e)⁻¹)⁻¹=y.e := by
    simp only [mul_inv_rev,inv_inv]
    field_simp
  have v : Z^7*(h/(Z^2*y.w))^2=y.V := by
    unfold Rel at hrel
    rw [div_pow,mul_pow,←pow_mul]
    apply (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 4 hZ) (pow_ne_zero 2 hw)))
    rw [mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 4 hZ) (pow_ne_zero 2 hw))]
    linear_combination Z^4*hrel
  ext <;> simp only [normalize,recover,w,v,e]
  all_goals field_simp
  ring

/-- This check compares the odd entries one by one against the chart
defined without adjoining a square root. -/
theorem odd_values (h ρ : E) (x : Raw E) (hr : ρ≠0) (hg : x.G≠0) :
    (normalize h (ρ^2) x).b = ρ^3*x.b/(ρ^7*x.G) ∧
    (normalize h (ρ^2) x).r = ρ^11*x.r/(ρ^7*x.G) ∧
    (normalize h (ρ^2) x).p = ρ^9*x.P/(ρ^7*x.G) ∧
    (normalize h (ρ^2) x).w = ρ^3*h/(ρ^7*x.G) ∧
    (normalize h (ρ^2) x).V = (ρ^7*x.G)^2 := by
  simp only [normalize]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp

theorem sign_same (h ρ : E) (x : Raw E) :
    normalize h ((-ρ)^2) x = normalize h (ρ^2) x := by rw [neg_sq]

#print axioms recover_normalize
#print axioms relation
#print axioms normalize_recover
#print axioms odd_values
#print axioms sign_same
end
end MF25.ReflectionSixthPacket.Chart

namespace MF25.ReflectionSixthPacket.Chart
open Polynomial (nthRootsFinset mem_nthRootsFinset)
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
variable {E : Type} [Field E]

/-- On the punctured chart the centered constant c is unchanged by
rotation. The other displayed exponents are reduced modulo three. -/
def rotate (q : E) (y : Normal E) : Normal E :=
  ⟨q*y.a,q*y.b,q^2*y.d,q*y.V,q*y.e,q*y.t,q*y.u,y.c,q^2*y.s,q^2*y.r,q*y.p,q*y.w⟩

theorem rotate_normalize (q : E) (hq : q^3=1) (h Z : E) (x : Raw E) :
    normalize h (q*Z) x = rotate q (normalize h Z x) := by
  have h0 : q≠0 := by intro e;rw [e] at hq;norm_num at hq
  have h2 : (q^2)⁻¹=q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    rw [mul_inv_cancel₀ (pow_ne_zero 2 h0),←pow_succ,hq]
  have h4 : q^4=q := by rw [pow_succ,hq,one_mul]
  have h5 : q^5=q^2 := by rw [pow_succ,h4,pow_two]
  have h6 : q^6=1 := by rw [show 6=3*2 by decide,pow_mul,hq,one_pow]
  have h7 : q^7=q := by rw [pow_succ,h6,one_mul]
  ext <;> simp only [normalize,rotate,mul_pow,h7,h6,h5,h4,div_eq_mul_inv,mul_inv_rev,h2] <;> ring

variable (A : E → Normal E → Prop) (h : E)

def ClosedUnderRotation :=
  ∀ q : E, q^3=1 → ∀ Z y, A Z y → A (q*Z) (rotate q y)

/-- The open conditions for the original equation and existence of a
representative in the chosen normalized family. -/
def Original (x : Raw E) :=
  x.F≠0 ∧ x.G≠0 ∧ x.alpha≠0 ∧ ∃ Z, Z^3*x.F=1 ∧ A Z (normalize h Z x)

abbrev Originals := {x : Raw E // Original A h x}
abbrev Lifts := Σ x : Originals A h, ↥(nthRootsFinset 3 (1/x.val.F))
abbrev ChartPoints :=
  {p : E × Normal E // p.1≠0 ∧ p.2.e≠0 ∧ p.2.w≠0 ∧ Rel h p.1 p.2 ∧ A p.1 p.2}

theorem at_all_roots (stable : ClosedUnderRotation A)
    (x : Originals A h) (W : E) (hw : W^3*x.val.F=1) :
    A W (normalize h W x.val) := by
  obtain ⟨Z,hz,ha⟩ := x.property.2.2.2
  have hZ : Z≠0 := by intro e;rw [e] at hz;norm_num at hz
  have hq : (W/Z)^3=1 := by
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero 3 hZ)]
    exact mul_right_cancel₀ x.property.1 (hw.trans hz.symm)
  have hh := stable _ hq Z _ ha
  rw [← rotate_normalize _ hq,div_mul_cancel₀ W hZ] at hh
  exact hh

def rescale (hh : h≠0) (stable : ClosedUnderRotation A) :
    Lifts A h → ChartPoints A h := fun p => by
  let Z := p.2.val
  let x := p.1
  have hr : Z^3 = 1/x.val.F := (mem_nthRootsFinset (by decide : 0<3) _).mp p.2.property
  have hf := (eq_div_iff x.property.1).mp hr
  have hz : Z≠0 := by intro e;rw [e] at hf;norm_num at hf
  have hd := pow_ne_zero 2 hz
  exact ⟨⟨Z,normalize h Z x.val⟩,hz,inv_ne_zero (mul_ne_zero hd x.property.2.2.1),
    div_ne_zero hh (mul_ne_zero hd x.property.2.1),relation h Z x.val hz x.property.2.1,
    at_all_roots A h stable x Z hf⟩

def unscale (hh : h≠0) : ChartPoints A h → Lifts A h := fun p => by
  let Z := p.val.1
  let y := p.val.2
  have hz : Z≠0 := p.property.1
  have he : y.e≠0 := p.property.2.1
  have hw : y.w≠0 := p.property.2.2.1
  have hr : Rel h Z y := p.property.2.2.2.1
  have ha : A Z y := p.property.2.2.2.2
  let x := recover h Z y
  have hf : x.F≠0 := inv_ne_zero (pow_ne_zero _ hz)
  have f : Z^3*x.F=1 := mul_inv_cancel₀ (pow_ne_zero _ hz)
  have hx : Original A h x := by
    refine ⟨hf,div_ne_zero hh (mul_ne_zero (pow_ne_zero _ hz) hw),
      inv_ne_zero (mul_ne_zero (pow_ne_zero _ hz) he),Z,f,?_⟩
    change A Z (normalize h Z (recover h Z y))
    rw [normalize_recover h Z y hh hz hw hr]
    exact ha
  exact ⟨⟨x,hx⟩,Z,(mem_nthRootsFinset (by decide : 0<3) _).mpr ((eq_div_iff hf).mpr f)⟩

theorem lifts_ext {a b : Lifts A h} (he : a.1.val=b.1.val) (hz : a.2.val=b.2.val) :
    a=b := by
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,v⟩
  have h1 : a=b := Subtype.ext he
  subst b
  have h2 : u=v := Subtype.ext hz
  subst v
  rfl

theorem unscale_rescale (hh : h≠0) (stable : ClosedUnderRotation A)
    (p : Lifts A h) : unscale A h hh (rescale A h hh stable p)=p := by
  rcases p with ⟨x,Z⟩
  have hr := (mem_nthRootsFinset (by decide : 0<3) _).mp Z.property
  have hf := (eq_div_iff x.property.1).mp hr
  have hz : Z.val≠0 := by intro e;rw [e] at hf;norm_num at hf
  exact lifts_ext A h (recover_normalize h Z.val x.val hh hz x.property.2.1 hf) rfl

theorem rescale_unscale (hh : h≠0) (stable : ClosedUnderRotation A)
    (p : ChartPoints A h) : rescale A h hh stable (unscale A h hh p)=p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact normalize_recover h p.val.1 p.val.2 hh p.property.1
      p.property.2.2.1 p.property.2.2.2.1

def liftEquiv (hh : h≠0) (stable : ClosedUnderRotation A) :
    Lifts A h ≃ ChartPoints A h where
  toFun := rescale A h hh stable
  invFun := unscale A h hh
  left_inv := unscale_rescale A h hh stable
  right_inv := rescale_unscale A h hh stable

#print axioms rotate_normalize
#print axioms at_all_roots
#print axioms unscale_rescale
#print axioms rescale_unscale
#print axioms liftEquiv
end
end MF25.ReflectionSixthPacket.Chart
