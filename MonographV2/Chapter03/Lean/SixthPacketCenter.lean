import SixthPacketDeck
import BRowScheme
import AffineB.Fiber
import NormalB.Fibers
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! The same ordered affine fiber, with the auxiliary quantity P₁₁
defined by the actual centered division and all eleven rows imposed.
No additional equation is imposed on either displacement. -/
namespace MF25.ReflectionSixthPacket.Chart
open MultiplicationBudget MultiplicationBudget.BRowBridge
open Polynomial
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 21000

variable {E : Type} [Field E] [CharZero E]

def rawRows (x : Raw E) : RowInput E :=
  ⟨x.a,x.b,x.d,x.F,x.G,x.alpha,x.t,x.u,x.c,x.s,x.r⟩

def attach (Y : E[X]) (w : RowInput E) : Raw E :=
  ⟨w.a,w.b,w.d,w.f,w.g,w.x,w.t,w.u,w.c,w.s,w.r,(pOf Y (sectionT Y w)).coeff 11⟩

theorem attach_prefix (y : AffineB.Labels E) (w : RowInput E) :
    let Y := NormalB.target y
    (attach Y w).P=w.x*hOf Y (sectionT Y w) :=
  (sectionT_rows (NormalB.target_top y) w).2.2.2.1

def Genuine (Y : E[X]) (x : Raw E) :=
  rows Y (rawRows x)=0 ∧ attach Y (rawRows x)=x

theorem genuine_iff (Y : E[X]) (x : Raw E) :
    Genuine Y x ↔ rows Y (rawRows x)=0 ∧ (pOf Y (sectionT Y (rawRows x))).coeff 11=x.P := by
  refine and_congr_right (fun _ => ⟨fun h => congrArg Raw.P h,fun h => ?_⟩)
  ext
  all_goals first | rfl | exact h

variable (Y : E[X]) (A : E → Normal E → Prop) (h : E)

/-- Keep both the normalized entrance and the genuine ordered equations
in the definition of the chart. -/
def physical (Z : E) (y : Normal E) :=
  Z≠0 ∧ y.e≠0 ∧ y.w≠0 ∧ Rel h Z y ∧
    A Z y ∧ Genuine Y (recover h Z y)

theorem physical_original (hh : h≠0) (x : Raw E) :
    Original (physical Y A h) h x ↔ Genuine Y x ∧ Original A h x := by
  constructor
  · rintro ⟨hf,hg,he,Z,hz,hZ,_,_,_,ha,hx⟩
    rw [recover_normalize h Z x hh hZ hg hz] at hx
    exact ⟨hx,hf,hg,he,Z,hz,ha⟩
  · rintro ⟨hx,hf,hg,he,Z,hz,ha⟩
    have hZ : Z≠0 := by intro e;rw [e] at hz;norm_num at hz
    refine ⟨hf,hg,he,Z,hz,hZ,inv_ne_zero (mul_ne_zero (pow_ne_zero _ hZ) he),
      div_ne_zero hh (mul_ne_zero (pow_ne_zero _ hZ) hg),relation h Z x hZ hg,ha,?_⟩
    rw [recover_normalize h Z x hh hZ hg hz]
    exact hx

theorem physical_closed (hh : h≠0) (stable : ClosedUnderRotation A) :
    ClosedUnderRotation (physical Y A h) := by
  rintro q hq Z y ⟨hZ,he,hw,hr,ha,hx⟩
  have h0 : q≠0 := by intro e;rw [e] at hq;norm_num at hq
  let x := recover h Z y
  have hG : x.G≠0 := div_ne_zero hh (mul_ne_zero (pow_ne_zero _ hZ) hw)
  have hF : (q*Z)^3*x.F=1 := by
    rw [mul_pow,hq,one_mul]
    exact mul_inv_cancel₀ (pow_ne_zero _ hZ)
  have eq : rotate q y=normalize h (q*Z) x := by
    rw [rotate_normalize _ hq]
    exact congrArg (rotate q) (normalize_recover h Z y hh hZ hw hr).symm
  have hqZ : q*Z≠0 := mul_ne_zero h0 hZ
  refine ⟨hqZ,mul_ne_zero h0 he,mul_ne_zero h0 hw,?_,stable q hq _ _ ha,?_⟩
  · rw [eq]
    exact relation _ _ _ hqZ hG
  · rw [eq,recover_normalize h _ x hh hqZ hG hF]
    exact hx

abbrev Source (y : AffineB.Labels E) :=
  {z : {v : AffineB.Labels E // AffineB.F v=NormalB.target y} //
    Original A h (attach (NormalB.target y) ((solutionEquiv y) z).val)}

def sourceEquiv (hh : h≠0) (y : AffineB.Labels E) :
    Source A h y ≃ Originals (physical (NormalB.target y) A h) h := by
  let e := solutionEquiv y
  let B := NormalB.target y
  let f : Source A h y → Originals (physical B A h) h := fun z =>
    ⟨attach B (e z.val).val,(physical_original B A h hh _).mpr
      ⟨⟨(e z.val).property,rfl⟩,z.property⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro z z' he
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun r => rawRows r.val) he
  · intro x
    obtain ⟨⟨hz,ha⟩,ho⟩ := (physical_original B A h hh x.val).mp x.property
    let u : {w : RowInput E // rows B w=0} := ⟨rawRows x.val,hz⟩
    have he : attach B (e (e.symm u)).val=x.val := by
      rw [e.apply_symm_apply]
      exact ha
    refine ⟨⟨e.symm u,?_⟩,Subtype.ext he⟩
    change Original A h (attach B (e (e.symm u)).val)
    rw [he]
    exact ho

#print axioms attach_prefix
#print axioms genuine_iff
#print axioms physical_original
#print axioms physical_closed
#print axioms sourceEquiv
end
end MF25.ReflectionSixthPacket.Chart

/-! The specified finite normalized center. The physical constant c
tends to 2/27 before translation. Nothing is assumed on u, and the
two shifts s and r remain independent. -/
namespace MF25.ReflectionSixthPacket.Chart
open MultiplicationBudget MultiplicationBudget.BRowBridge
open Polynomial
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 21000
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]

def center (v : Valuation E Γ) (Z : E) (y : Normal E) : Prop :=
  v Z<1 ∧ v y.a<1 ∧ v y.b<1 ∧ v y.d<1 ∧ v y.s<1 ∧ v y.V<1 ∧
    v y.e<1 ∧ v y.t<1 ∧ v y.p<1 ∧ v y.c<1 ∧ v y.r<1 ∧ v y.w<1

theorem center_closed (v : Valuation E Γ) : ClosedUnderRotation (center v) := by
  intro q hq Z y hc
  have hv : v q=1 := (pow_eq_one_iff_of_nonneg zero_le (by decide : (3:ℕ)≠0)).mp
    (by rw [←map_pow,hq,map_one])
  simpa only [center,rotate,map_mul,map_pow,hv,one_pow,one_mul] using hc

variable [CharZero E]

theorem avoid_bad_loci (y : AffineB.Labels E) (hy : AlgebraicIndependent ℚ y) :
    AffineB.Clear y := by
  obtain ⟨p,hp,h⟩ := AffineB.clear_open
  exact h y (fun e => hp (algebraicIndependent_iff.mp hy p e))

def orderedFiber (f : E[X]) (hf : f.coeff 32≠0) (y : AffineB.Labels E)
    (hy : AlgebraicIndependent ℚ y) (he : NormalB.normalized f=NormalB.target y) :
    NormalB.Solutions f ≃ AffineB.Fiber y := by
  have e := NormalB.centerFiber f hf
  rw [he] at e
  exact e.trans (AffineB.matchFiber (avoid_bad_loci y hy))

abbrev OrderedCenter (v : Valuation E Γ) (h : E) (f : E[X]) (hf : f.coeff 32≠0)
    (y : AffineB.Labels E) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized f=NormalB.target y) :=
  {x : NormalB.Solutions f // Original (center v) h
    (attach (NormalB.target y) ((solutionEquiv y) (orderedFiber f hf y hy he x)).val)}

def orderedCenterEquiv (v : Valuation E Γ) (h : E) (hh : h≠0)
    (f : E[X]) (hf : f.coeff 32≠0) (y : AffineB.Labels E) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized f=NormalB.target y) :
    OrderedCenter v h f hf y hy he ≃
      Originals (physical (NormalB.target y) (center v) h) h := by
  let e := orderedFiber f hf y hy he
  let lift : OrderedCenter v h f hf y hy he → Source (center v) h y :=
    fun x => ⟨e x.val,x.property⟩
  have hinj : Function.Injective lift := by
    intro x x' eq
    exact Subtype.ext (e.injective (congrArg Subtype.val eq))
  have hsurj : Function.Surjective lift := by
    intro z
    obtain ⟨x,hx⟩ := e.surjective z.val
    refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
    change Original _ _ (attach _ ((solutionEquiv y) (e x)).val)
    rw [hx]
    exact z.property
  exact (Equiv.ofBijective lift ⟨hinj,hsurj⟩).trans
    (sourceEquiv (center v) h hh y)

#print axioms center_closed
#print axioms avoid_bad_loci
#print axioms orderedFiber
#print axioms orderedCenterEquiv
end
end MF25.ReflectionSixthPacket.Chart
