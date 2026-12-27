import FirstPeakTenthQuarticEdges

/-! The normalized odd direction cannot survive at any of the three relative-constant endpoints. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
namespace Rescaled
set_option maxHeartbeats 7800000
set_option maxRecDepth 62000
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _
local notation "φ" => embed K
local notation "ε" => line K
variable {u p a b : K} {w : RowInput K}

def signedHead (u : K) (w : RowInput K) (p : K) :=
  Head w.d w.f u (3*u-8*w.b) w.g p (J 1 u w.b w.d p) (N 1 u w.b w.d w.f w.g)

theorem nonzero (h : test u w p a b) (x : w.x=0) (t : w.t=0) (v : w.u=0) (c : w.c=0)
    (ha : w.a=1) (hb : b≠0) :
    let l := 3*u-8*w.b
    let j := J 1 u w.b w.d p
    let n := N 1 u w.b w.d w.f w.g
    p=0 ∧ a*(-8)=2*b*w.f ∧ a*l=2*b*w.g ∧ a*(-5*l)=2*b*j ∧
      a*(-8*w.g+l*w.f-j)+b*n=0 := by
  let d := node w u p
  let j := J 1 u w.b w.d p
  let n := N 1 u w.b w.d w.f w.g
  let l := 3*u-8*w.b
  obtain ⟨g,eq⟩ := assemble_test h x t v c
  have two : IsUnit (2:DualNumber K) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:K)≠0)).map φ
  obtain ⟨_,_,q,f,k,r,m⟩ := nonzero_constant g ((isUnit_iff_ne_zero.mpr hb).map φ) eq two
  obtain ⟨a0,b0,_,hH,hJ,hN⟩ := parameters w u p ha
  rw [a0] at f
  rw [b0] at k
  rw [hH,hJ] at r
  rw [a0,b0,hJ,hN] at m
  change φ a*(-8)=2*φ b*φ w.f at f
  change φ a*(ε*φ l)=2*φ b*(ε*φ w.g) at k
  change φ a*(ε*φ (-5*l))=2*φ b*(ε*φ j) at r
  change φ a*(-8*(ε*φ w.g)+ε*φ l*φ w.f-ε*φ j)+φ b*(ε*φ n)=0 at m
  refine ⟨detect _ q,?_,?_,?_,?_⟩
  · apply (embed K).injective
    rw [map_mul,map_mul,map_mul,map_neg,map_ofNat,map_ofNat]
    exact f
  · apply sub_eq_zero.mp
    apply detect
    change ε*φ (a*l-2*b*w.g)=0
    simp only [map_sub,map_mul,map_ofNat]
    linear_combination k
  · apply sub_eq_zero.mp
    apply detect
    change ε*φ (a*(-5*l)-2*b*j)=0
    simp only [map_sub,map_mul,map_neg,map_ofNat] at r ⊢
    linear_combination r
  apply detect
  change ε*φ (a*(-8*w.g+l*w.f-j)+b*n)=0
  simp only [map_add,map_mul,map_neg,map_ofNat,map_sub]
  linear_combination m

theorem zero (h : test u w p 1 0) (x : w.x=0) (t : w.t=0) (v : w.u=0) (c : w.c=0)
    (ha : w.a=1) (head : signedHead u w p) : False := by
  let d := node w u p
  let j := J 1 u w.b w.d p
  let m := 3*w.b-u
  obtain ⟨g,eq⟩ := assemble_test h x t v c
  rw [map_one,map_zero] at eq
  have two : IsUnit (2:DualNumber K) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:K)≠0)).map φ
  obtain ⟨a0,b0,l0,_,hJ,_⟩ := parameters w u p ha
  have s := zero_s eq
  rw [a0] at s
  have sa : 3*w.s= -8 := by
    apply (embed K).injective
    rw [map_mul,map_neg,map_ofNat,map_ofNat]
    exact s
  have sn : w.s≠0 := by intro u;rw [u] at sa;norm_num at sa
  have sq : w.s= -8/3 := by linear_combination sa/3
  have us : IsUnit d.s := (isUnit_iff_ne_zero.mpr sn).map φ
  obtain ⟨_,_,b,e,r⟩ := zero_constant g eq us two
  rw [b0] at b
  have l : 3*u-8*w.b=0 := detect _ b
  have m0 : m=u/8 := by unfold m;linear_combination -3*l/8
  rw [l0] at e
  rw [hJ] at r
  change ε*φ w.g= -(ε*φ m)*(φ w.s)^2 at e
  change ε*φ j-ε*φ p=φ w.s*(ε*φ w.g) at r
  have ge : w.g= -m*w.s^2 := by
    apply sub_eq_zero.mp
    apply detect
    rw [map_sub,map_mul,map_neg,map_pow]
    linear_combination e
  have je : j-p=w.s*w.g := by
    apply sub_eq_zero.mp
    apply detect
    rw [map_sub,map_sub,map_mul]
    linear_combination r
  rw [sq,m0] at ge
  rw [sq] at je
  exact tiny_constant head l (by linear_combination ge) (by unfold j at je;linear_combination je)

#print axioms nonzero
#print axioms zero
theorem impossible (h : test u w p a b) (x : w.x=0) (t : w.t=0) (v : w.u=0) (c : w.c=0)
    (ha : w.a=1) (head : signedHead u w p) (sg : 15*w.d^2-3*w.d+4≠0)
    (norm : a=1 ∨ a=0 ∧ b=1) : False := by
  rcases norm with rfl|⟨rfl,rfl⟩
  · by_cases z : b=0
    · subst b;exact zero h x t v c ha head
    obtain ⟨p0,f,l,k,r⟩ := nonzero h x t v c ha z
    simp only [one_mul] at f l k r
    exact unit_constant head b f l k p0 r
  obtain ⟨p0,_,l,k,r⟩ := nonzero h x t v c ha one_ne_zero
  simp only [zero_mul,mul_one,one_mul,zero_add] at l k r
  exact large_constant head sg (by linear_combination -l/2) p0
    (by linear_combination -k/2) r

#print axioms impossible
end Rescaled
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
