import FirstPeakFifthLowPlace
import FirstPeakFifthTerminal

/-! Read all fifteen outputs on the residue field after division by the specified powers of the sixth root of the common coefficient bound. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Tail
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000
open IsLocalRing FiniteLayer Semilinear StagesB MF25.BGenericSquare
variable {F : Type} [Field F]
def labelPart (v : ℕ → F) := (128*v 4-112*v 3*v 1+35*v 1^3)/384
def valueAt (v : ℕ → F) : Fin 15 → F :=
  let D := v 5
  let b := labelPart v
  let u := v 6
  let l := v 9
  let a := 5*l^2/16+b
  ![-1/3,-1/27,-8*D,-2*v 7-v 8/3+l,(l-v 7)/3,a-4*u/3-2*v 10/9,-2*u/3,
    1/3,2*D*(u-a),-3*D*a,4*u/3-a,5/3,-a,5*D,2*D^2]

theorem entry_read [CharZero F] (v : ℕ → F) (i : Fin 15) :
    (initial.getD i.val nul).read v=valueAt v i := by
  have let0 (j : ℕ) (hj : j<42) : (letter j).read v=v (j+1) := by
    rw [letter,sym_eq _ _ _ hj (by decide),pow_zero,one_mul]
  fin_cases i <;>
    simp [initial,valueAt,labelPart,num_read,let0 0 (by decide),let0 2 (by decide),
      let0 3 (by decide),let0 4 (by decide),let0 5 (by decide),let0 6 (by decide),
      let0 7 (by decide),let0 8 (by decide),let0 9 (by decide)] <;> norm_num <;> ring

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)] {Y0 : K[X]} {w : RowInput K} {u : K}
    (h : Window A Y0 w u)

include h
theorem Window.result (hc : CenteredAtZero A.valuation) (i : Fin 15) :
    let D := Thin.input Y0 w w.t⁻¹
    reads A (observations D w.t⁻¹ ((w.t⁻¹)^2*w.c) i/u^levelOf i)
      (valueAt (red A ∘ vector Y0 w u) i) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  have hn : residue A (h.vec 0)=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact h.sm
  have non : ¬IsUnit (h.vec 0) := fun j => (j.map (residue A)).ne_zero hn
  obtain ⟨e,k⟩ := precision h.vec h.part h.model.overY_top (prefix_top _ _ _)
    h.Z0 h.Q0 non h.models i
  have r := read_scalar ((initial.getD i.val nul).read h.vec+h.vec 0*e)
  have a : (rat (residue A)) ∘ h.vec=red A ∘ vector Y0 w u :=
    funext fun j => (red_of (h.vec j)).symm
  rw [map_add,map_mul,hn,zero_mul,add_zero] at r
  have f : residue A ((initial.getD i.val nul).read h.vec)=
      valueAt (red A ∘ vector Y0 w u) i := by
    change rat (residue A) _=_
    rw [expr_map,a,entry_read]
  rw [f] at r
  have t := natural A.subtype h.part h.model.overY_top (prefix_top _ _ _) h.Z0 h.Q0 i
  obtain ⟨d,x,y⟩ := h.up
  rw [d,x,y,k,map_mul,map_pow,show A.subtype (h.vec 0)=u from rfl] at t
  dsimp only
  rw [t,mul_div_cancel_left₀ _ (pow_ne_zero _ h.nz)]
  exact r

#print axioms entry_read
#print axioms Window.result
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc

/-! All normalized coefficient equations at both relative sizes. When the quotient is too small to survive, the two displacement equations still force the label alone to dominate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
variable {K : Type} [Field K]

structure Initial (d q t r f z l x a k p j n h : K) : Prop where
  hz : z=2*q*d
  hl : l=3*d+2*q
  ha : a=f-d^2*t+z*t/3
  hx : x=d*a
  hk : k=3*x+2*q*f+z*t*(2*d-l+q/3)
  hn : n= -2*f/3
  he : j+p/2=5*l^3*t/128+3*l*r/8
  hm : j-p=k+l*f-2*x-2*d*f+q*n+z*t*(l-d)/3
  hp : q*p=2*x*d+z*n-z^2*t/27
  hh : h=4*x*d+q*(2*j-p)-z*(5*l^2*t/16-4*f/3+r-2*z*t/9)
  top : d≠0 ∨ q≠0 ∨ x≠0 ∨ l≠0 ∨ k≠0 ∨ p≠0 ∨ h≠0

structure Extra (d q e f r t z l a k p j n h : K) : Prop where
  product : h=e*p
  equation : j=e*n
  six : 2*q*(k-l*f-e*(5*l^2*t/16+r)+e^3*t/3)+e^2*(f-a)=0
  three : 2*q*(2*k*l-h-(j-p)*l-e*(-5*k/3+5*l^3*t/16-5*l*f/3+l*r+5*(j-p)/3)-
    e^2*(5*l^2*t/16-4*f/3+r))+e^2*(-k+(j-p)-l*a)=0

variable [CharZero K] {d q e f r t z l x a k p j n h : K}
    (b : Initial d q t r f z l x a k p j n h)
include b

theorem Initial.nonzero : d≠0 ∨ q≠0 := by
  by_contra! e
  obtain ⟨d0,q0⟩ := e
  obtain ⟨r0,r1,_,r3,r4,_,r6,r7,_,r9,m⟩ := b
  simp only [d0,q0] at r0 r1 r3 r4 r7 r9 m
  simp only [zero_mul,mul_zero,zero_add,add_zero,sub_zero] at r0 r1 r3
  simp only [r0,r1,r3] at r4 r7 r9
  rw [r1] at r6
  rw [r4] at r7
  have p0 : p=0 := by linear_combination 2*(r6-r7)/3
  have h0 : h=0 := by linear_combination r9
  simp only [ne_eq,not_true_eq_false,false_or,r3,r1,r4,p0,h0,r0,
    zero_mul,zero_add,add_zero,mul_zero] at m

theorem Initial.normalize (c : Extra d q e f r t z l a k p j n h) :
    cone d q e f r t := by
  obtain ⟨z0,l0,a0,x0,k0,n0,u,m,v,w,_⟩ := b
  obtain ⟨h0,j0,s,i⟩ := c
  have p0 : p=5*l^3*t/64+3*l*r/4-2*j := by linear_combination 2*u
  rw [h0] at w i
  rw [p0,j0,n0,k0,x0,a0,l0,z0] at i
  rw [p0,j0,n0,k0,x0,a0,l0,z0] at m
  rw [p0,j0,n0,x0,a0,l0,z0] at v
  rw [p0,j0,n0,x0,a0,l0,z0] at w
  rw [k0,x0,a0,l0,z0] at s
  dsimp only [cone]
  exact ⟨by linear_combination v,by linear_combination m,by linear_combination w,
    by linear_combination s,by linear_combination i⟩

theorem Initial.weak (p0 : p=0) (n0 : n=0) (top : f≠0 ∨ r≠0 ∨ t≠0) :
    f=0 ∧ q≠0 := by
  have f0 : f=0 := by have e := b.hn;rw [n0] at e;linear_combination 3*e/2
  refine ⟨f0,?_⟩
  intro q0
  have d0 := b.nonzero.resolve_right (not_not.mpr q0)
  have z0 : z=0 := by rw [b.hz,q0,mul_zero,zero_mul]
  have x0 : x=0 := by
    have v := b.hp
    rw [z0,q0] at v
    exact (mul_eq_zero.mp (show x*d=0 by linear_combination -v/2)).resolve_right d0
  have a0 := (mul_eq_zero.mp (b.hx.symm.trans x0)).resolve_left d0
  have t0 : t=0 := by
    have v := b.ha
    rw [z0,f0,a0] at v
    exact (mul_eq_zero.mp (show d^2*t=0 by linear_combination v)).resolve_left (pow_ne_zero _ d0)
  have k0 : k=0 := by rw [b.hk,x0,q0,z0];ring
  have j0 : j=0 := by rw [←sub_zero j,←p0,b.hm,x0,k0,q0,f0,z0];ring
  have r0 : r=0 := by
    have v := b.he
    rw [b.hl,j0,p0,q0,t0] at v
    exact (mul_eq_zero.mp (show d*r=0 by linear_combination -8*v/9)).resolve_left d0
  exact top.elim (fun t => t f0) (fun a => a.elim (fun u => u r0) (fun u => u t0))

theorem Initial.strong (c : Extra d q e f r t z l a k p j n h) (sep : r*t=0)
    (chart : q=1 ∨ q=0 ∧ d=1) (top : f≠0 ∨ r≠0 ∨ t≠0) : False :=
  no_cone (b.normalize c) sep chart top

#print axioms Initial.nonzero
#print axioms Initial.normalize
#print axioms Initial.weak
#print axioms Initial.strong
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
