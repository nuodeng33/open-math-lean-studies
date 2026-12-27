import FirstPeakTenthLift
import FirstPeakTenthHeadRead
import FirstPeakSixStrip
import FirstPeakTenthCuts

/-! Read each of the three directional columns on the exact square-zero model. Inverting 2 and 6 only uses the residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {E : Type} [Field E] [CharZero E]
local instance : Algebra ℚ (DualNumber E) := secondDualRatAlgebra _

def headWord (a u b d f g p : E) : ℕ → DualNumber E
  | 0 => line E
  | 1 => embed E u
  | 2 => embed E b
  | 3 => embed E d
  | 4 => embed E f
  | 5 => embed E g
  | 6 => embed E p
  | 7 => embed E a
  | _ => 0

def yTop (u : E) := X^32+C (line E*embed E u)*X^29
def point (w : RowInput E) (u p : E) :=
  trial (yTop u) (Head.raw (headWord w.a u w.b w.d w.f w.g p)) (line E*embed E p)

variable {mode : Bool} {w : RowInput E} {u a p : E}

theorem top_point (h : TopLimit mode u w a p) (t : w.t=0) (c : w.c=0)
    (s : w.s=0) (r : w.r=0) :
    TopEquations mode (point w u p) (embed E a) (line E*embed E p) := by
  let j := embed E
  let o := line E
  have labels' : j ∘ single u=single (j u) := by
    funext i
    by_cases eq29 : i.val=29 <;> simp [single,eq29]
  have data : vary (mapInput (rat j) w) o=Head.raw (headWord w.a u w.b w.d w.f w.g p) := by
    simp [vary,Head.raw,headWord,mapInput,t,c,s,r,rat,j,o]
  apply (top_iff mode _ _ _ _).mp
  intro i hi
  have x := h i hi
  change family mode (j ∘ single u) (mapInput (rat j) w) (j a) (j p) o i=0 at x
  rw [Direction.family,labels',square_label,data] at x
  exact x

def J (a u b d p : E) := (5*a*(a^2*u+(6*d-5*a^2)*(3*u-8*b))-p)/2
def N (a u b d f g : E) :=
  (-3*(10*d-a^2)*a^3*u-3*(30*d^2-50*a^2*d-3*a^4)*a*(3*u-8*b)-4*f*g)/6

theorem recover (w : RowInput E) (u p : E) :
    let v := point w u p
    let j := embed E
    let z := line E
    v.H=z*j (-5*w.a*(3*u-8*w.b)) ∧ v.J=z*j (J w.a u w.b w.d p) ∧
      v.N=z*j (N w.a u w.b w.d w.f w.g) := by
  let y := headWord w.a u w.b w.d w.f w.g p
  let z := line E
  let j := embed E
  let v := point w u p
  obtain ⟨h,k,r⟩ := Head.high y (show y 0^(1+1)=0 from nil)
  change v.H=z*(-5*j w.a*(3*j u-8*j w.b)) at h
  change 2*v.J+z*j p=z*(5*j w.a*(j w.a*j w.a*j u+(6*j w.d-5*j w.a*j w.a)*
    (3*j u-8*j w.b))) at k
  change 6*v.N=z*(-3*(10*j w.d-j w.a*j w.a)*j w.a*j w.a*j w.a*j u-
    3*(30*j w.d*j w.d-50*j w.a*j w.a*j w.d-3*j w.a*j w.a*j w.a*j w.a)*j w.a*
    (3*j u-8*j w.b)-4*j w.f*j w.g) at r
  constructor
  · change v.H=z*j (-5*w.a*(3*u-8*w.b))
    rw [map_mul,map_mul,map_neg,map_sub,map_mul,map_mul,map_ofNat,map_ofNat,map_ofNat]
    exact h
  constructor
  · have t : 2*J w.a u w.b w.d p=5*w.a*(w.a*w.a*u+(6*w.d-5*w.a*w.a)*
        (3*u-8*w.b))-p := by unfold J;ring
    have nz : IsUnit (j 2) := (isUnit_iff_ne_zero.mpr (by norm_num : (2:E)≠0)).map j
    change v.J=z*j (J w.a u w.b w.d p)
    apply nz.mul_left_cancel
    rw [mul_left_comm (j 2) z,←map_mul,t]
    simp only [map_add,map_mul,map_sub,map_ofNat]
    linear_combination k
  have t : 6*N w.a u w.b w.d w.f w.g= -3*(10*w.d-w.a*w.a)*w.a*w.a*w.a*u-
      3*(30*w.d*w.d-50*w.a*w.a*w.d-3*w.a*w.a*w.a*w.a)*w.a*(3*u-8*w.b)-
      4*w.f*w.g := by unfold N;ring
  have nz : IsUnit (j 6) := (isUnit_iff_ne_zero.mpr (by norm_num : (6:E)≠0)).map j
  change v.N=z*j (N w.a u w.b w.d w.f w.g)
  apply nz.mul_left_cancel
  rw [mul_left_comm (j 6) z,←map_mul,t]
  simp only [map_mul,map_sub,map_ofNat,map_neg]
  exact r

theorem profile (h : TopLimit mode u w a p) (t : w.t=0) (c : w.c=0)
    (s : w.s=0) (r : w.r=0) :
    let h := -5*w.a*(3*u-8*w.b)
    let j := J w.a u w.b w.d p
    let n := N w.a u w.b w.d w.f w.g
    if mode then j=a*n ∧ h=a*p else n=a*j ∧ p=a*h := by
  have z := top_point h t c s r
  obtain ⟨f,k,l⟩ := recover w u p
  have read {b d : E} (e : line E*embed E b=embed E a*(line E*embed E d)) : b=a*d := by
    apply sub_eq_zero.mp
    apply detect
    rw [map_sub,map_mul,mul_sub,e,mul_left_comm (embed E a),sub_self]
  cases mode
  · change (point w u p).N=embed E a*(point w u p).J ∧
      line E*embed E p=embed E a*(point w u p).H at z
    rw [f,k,l] at z
    exact ⟨read z.1,read z.2⟩
  change (point w u p).J=embed E a*(point w u p).N ∧
    (point w u p).H=embed E a*(line E*embed E p) at z
  rw [f,k,l] at z
  exact ⟨read z.1,read z.2⟩

#print axioms top_point
#print axioms recover
#print axioms profile
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The independent odd direction at the actual tenth unit, whether the quotient parameter is bounded or unbounded. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K} {o : K}
    (m : Active A Y w o)

variable [Algebra PencilField K] (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
include m h hc

theorem split_profile :
    let z := pointed A w o
    let u := red A (Y.coeff 29/o)
    let p := red A (entry Y w/o)
    let j := J z.a u z.b z.d p
    let n := N z.a u z.b z.d z.f z.g
    (A.valuation w.x≤1 → n=red A w.x*j ∧ p=red A w.x*(-5*z.a*(3*u-8*z.b))) ∧
    (1<A.valuation w.x → j=0 ∧ -5*z.a*(3*u-8*z.b)=0) := by
  dsimp only
  constructor
  · intro hx
    exact profile (lift_high m h hc false w.x hx rfl) rfl rfl rfl rfl
  intro hx
  have e : A.valuation w.x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hx
  have k := lift_high m h hc true w.x⁻¹ e.le (inv_mul_cancel₀
    (A.valuation.pos_iff.mp (zero_lt_one.trans hx)))
  rw [(red_vanish e.le).mpr e] at k
  have s := profile k rfl rfl rfl rfl
  simpa only [ite_true,zero_mul] using s

theorem independent_head (a : w.a=1) :
    let z := pointed A w o
    let u := red A (Y.coeff 29/o)
    let p := red A (entry Y w/o)
    let j := J 1 u z.b z.d p
    let n := N 1 u z.b z.d z.f z.g
    Head z.d z.f u (3*u-8*z.b) z.g p j n := by
  let z := pointed A w o
  let u := red A (Y.coeff 29/o)
  let p := red A (entry Y w/o)
  let j := J 1 u z.b z.d p
  let n := N 1 u z.b z.d z.f z.g
  let l := 3*u-8*z.b
  have one : z.a=1 := by change red A w.a=1;rw [a,red_one]
  have sp := split_profile m h hc
  dsimp only at sp
  rw [one] at sp
  have prod : p*j= -5*l*n := by
    rcases le_or_gt (A.valuation w.x) 1 with t|t
    · obtain ⟨q,r⟩ := sp.1 t
      change n=red A w.x*j at q
      change p=red A w.x*(-5*1*l) at r
      rw [q,r]
      ring
    obtain ⟨q,r⟩ := sp.2 t
    change j=0 at q
    change -5*1*l=0 at r
    rw [mul_one] at r
    rw [r,q,mul_zero,zero_mul]
  have eq : 2*j+p=5*(u+(6*z.d-5)*l) := by unfold j J l;ring
  have sn : 6*n= -3*(10*z.d-1)*u-3*(30*z.d^2-50*z.d-3)*l-4*z.f*z.g := by
    unfold n N l;ring
  refine ⟨?_,eq,sn,prod⟩
  change u≠0 ∨ l≠0 ∨ z.g≠0
  by_contra! e
  obtain ⟨x,y,g⟩ := e
  have b : z.b=0 := by unfold l at y;linear_combination (3*x-y)/8
  have z0 : p=0 := by
    rw [y,mul_zero,zero_mul] at prod
    rcases mul_eq_zero.mp prod with v|v
    · exact v
    rw [x,y,v] at eq
    linear_combination eq
  rcases active m with k|k|k|k
  · exact k x
  · exact k b
  · exact k g
  exact k z0

#print axioms split_profile
#print axioms independent_head
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Control the true prefix at all small odd pivots, with no bound on the even or odd low displacements. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    {x : AffineB.Fiber (target K dst₁)} {ρ : K}

theorem pivot [CharZero (ResidueField A)] (m : Active A Y w o)
    (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation) :
    let v := A.valuation
    let z := pointed A w o
    let u := red A (Y.coeff 29/o)
    let p := red A (entry Y w/o)
    v o=max (v (Y.coeff 29)) (max (v w.b) (v w.g)) ∧
    (v w.a<1 → v (entry Y w)<v o ∧ (v w.x≤1 → v w.f=1 → v w.g<v o)) ∧
    (w.a=1 → 1<v w.x → 3*u=8*z.b ∧ J 1 u z.b z.d p=0) := by
  let v := A.valuation
  let z := pointed A w o
  let u := red A (Y.coeff 29/o)
  let p := red A (entry Y w/o)
  have s := split_profile m h hc
  dsimp only at s
  have eq : p*J z.a u z.b z.d p=
      -5*z.a*(3*u-8*z.b)*N z.a u z.b z.d z.f z.g := by
    rcases le_or_gt (v w.x) 1 with r|r
    · obtain ⟨a,b⟩ := s.1 r
      change N z.a u z.b z.d z.f z.g=red A w.x*J z.a u z.b z.d p at a
      change p=red A w.x*(-5*z.a*(3*u-8*z.b)) at b
      rw [a,b]
      ring
    obtain ⟨a,b⟩ := s.2 r
    rw [a,b,zero_mul,mul_zero]
  obtain ⟨_,_,g,q⟩ := sizes m
  have e : v o=max (v (Y.coeff 29)) (max (v w.b) (v w.g)) := by
    have hi : max (v (Y.coeff 29)) (max (v w.b) (v w.g))≤v o := by
      rw [m.largest]
      exact max_le_max le_rfl (max_le_max le_rfl (le_max_left _ _))
    symm
    apply hi.eq_of_not_lt
    intro low
    obtain ⟨l,t,k⟩ := (show v (Y.coeff 29)<v o ∧ v w.b<v o ∧ v w.g<v o by
      simpa only [max_lt_iff] using low)
    have zero {x : K} (e : v x<v o) : red A (x/o)=0 := by
      have t : A.valuation (x/o)<1 := by
        rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr m.nz)]
        exact e
      exact (red_vanish t.le).mpr t
    have a : u=0 := zero l
    have c : z.b=0 := zero t
    have r : z.g=0 := zero k
    rw [J,a,c] at eq
    have d : p=0 := sq_eq_zero_iff.mp (by linear_combination -2*eq)
    rcases active m with n|n|n|n
    · exact n a
    · exact n c
    · exact n r
    exact n d
  refine ⟨e,?_,?_⟩
  · intro small
    have a : z.a=0 := (red_vanish h.a).mpr small
    have p0 : p=0 := by
      rw [a,J] at eq
      exact sq_eq_zero_iff.mp (by linear_combination -2*eq)
    have strict {x : K} (k : v (x/o)≤1) (m0 : red A (x/o)=0) : v x<v o := by
      have n := (red_vanish k).mp m0
      rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr m.nz)] at n
      exact n
    refine ⟨strict q p0,?_⟩
    intro r f
    have k : N z.a u z.b z.d z.f z.g=red A w.x*J z.a u z.b z.d p := (s.1 r).1
    rw [a,p0,N,J] at k
    have n : z.f≠0 := fun bad => ((red_vanish h.f).mp bad).ne f
    exact strict g ((mul_eq_zero.mp (show z.f*z.g=0 from
      by linear_combination -3*k/2)).resolve_left n)
  intro a x
  have t : z.a=1 := by change red A w.a=1;rw [a,red_one]
  have hf : J z.a u z.b z.d p=0 ∧ -5*z.a*(3*u-8*z.b)=0 := s.2 x
  rw [t] at hf
  exact ⟨by linear_combination -hf.2/5,hf.1⟩

#print axioms pivot
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
