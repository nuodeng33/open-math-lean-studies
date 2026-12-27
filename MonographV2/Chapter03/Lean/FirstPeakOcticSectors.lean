import FirstPoleWideMixedB
import FirstPeakOcticGrowth

/-! The odd response of the low displacement at a quartic pole. The ninth identity retains its scaled constant product even when the relative constant itself has a pole. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Octic
open Tenth Direction Dilation PencilTwist
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000

open Quartic Tenth.Rescaled
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _
local notation "φ" => embed K
local notation "ε" => line K

theorem edge {u p a b : K} {w : RowInput K}
    (h : test u w p a b) (x : w.x=0) (t : w.t=0) (v : w.u=0) (c : w.c=0) :
    a*(3*u-8*w.b)=3*a*w.r+2*b*w.g := by
  let d := node w u p
  let l := 3*u-8*w.b
  obtain ⟨g,eq⟩ := assemble_test h x t v c
  let y := headWord w.a u w.b w.d w.f w.g p
  obtain ⟨_,e,_⟩ := section_edges y (show y 0^(1+1)=0 from nil)
  have e1 : d.B-2*d.l=ε*φ l := by
    change d.B-2*d.l=ε*(3*φ u-8*φ w.b) at e
    simp only [l,map_sub,map_mul,map_ofNat]
    exact e
  have e2 : φ a*(d.B-2*d.l)=3*φ a*d.r+2*φ b*d.G := by
    by_cases h : b=0
    · rw [h,map_zero] at eq ⊢
      have e : low d 0 (φ a) 0 (3*d.r-(d.B-2*d.l)) 5=0 := congrFun eq 6
      simp only [Tenth.Rescaled.low,zero_mul,add_zero] at e
      linear_combination e
    have two : IsUnit (2:DualNumber K) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:K)≠0)).map φ
    obtain ⟨_,r,_,_,m,_⟩ := nonzero_constant g ((isUnit_iff_ne_zero.mpr h).map φ) eq two
    rw [r,m,mul_zero,zero_add]
  rw [e1] at e2
  change φ a*(ε*φ l)=3*φ a*(ε*φ w.r)+2*φ b*(ε*φ w.g) at e2
  apply sub_eq_zero.mp
  apply detect
  change ε*φ (a*l-(3*a*w.r+2*b*w.g))=0
  simp only [map_sub,map_add,map_mul,map_ofNat]
  linear_combination e2

variable [Algebra PencilField K] {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    (h : Growth A Y w o) (model : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
include h model hc

theorem ninth (a : A.valuation w.a<1) :
    let z := w.t⁻¹
    let q := z^2*w.c
    red A (w.g/o)=2*red A (q*w.r/o) := by
  let v := A.valuation
  let z := w.t⁻¹
  let q := z^2*w.c
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let O := Y%ₘT
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have small : v z<1 := by rw [show z=w.t⁻¹ from rfl,map_inv₀];exact inv_lt_one_of_one_lt₀ h.ht
  have e : z*w.t=1 := inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans h.ht))
  have m := graded h.active model hc
  have t0 := Tenth.top model
  have unit : v (z*w.t)≤1 := by rw [e,map_one]
  have p := (((t0.scaled z).products (m.scaled small.le) unit h.quadratic.le h.linear
    h.active.small.le two).1)
  rw [coeff_C_mul,show z*w.c*(z*P.coeff 11)=q*P.coeff 11 by unfold q;ring] at p
  have sa : v (V.coeff 6)<1 := by
    rw [show V.coeff 6=Y.coeff 30-2*w.a from (actual_second_H_constant model.center w).1]
    exact v.map_sub_lt (model.small 30) (by rwa [map_mul,two,one_mul])
  have div {r : K} (f : v r≤v o) : v (r/o)≤1 := by
    rw [map_div₀,div_le_one₀ (v.pos_iff.mpr h.active.nz)]
    exact f
  have t := (m.upper_errors h.active.small.le small.le h.quadratic.le h.linear).2.2
  have q0 := (reads.of_lt small).mul (reads.of_le (div t))
  have q1 := (reads.of_le (div h.effect)).twice
  have q2 := (reads.of_lt sa).mul (reads.of_le (div p))
  have q3 := ((reads.odd (i:=1) h.active.nz m.w (by decide)).mul
    (reads.of_lt h.quadratic)).mul (reads.of_lt h.quadratic)
  have q4 := ((reads.of_lt sa).twice.mul (reads.of_lt h.quadratic)).mul
    (reads.of_le (div h.linear))
  have q5 := (((q0.add q1).sub q2).sub q3).add q4
  simp only [zero_mul,mul_zero,sub_zero,zero_add,add_zero] at q5
  have e9 := (t0.normalized e).2.2
  rw [(sectionT_ok model.center w).L5] at e9
  have actual : reads A (w.g/o) (2*red A (q*w.r/o)) := by
    convert q5 using 1
    linear_combination e9/o
  exact actual.2

theorem related [CharZero (ResidueField A)] :
    let z := w.t⁻¹
    let q := z^2*w.c
    let l := 3*red A (Y.coeff 29/o)-8*red A (w.b/o)
    let r := red A (z*w.r/o)
    let g := red A (w.g/o)
    (A.valuation q≤1 → l=3*r+2*red A q*g) ∧ (1<A.valuation q → g=0) := by
  intro z q l r g
  let v := A.valuation
  have small : v z<1 := by rw [show z=w.t⁻¹ from rfl,map_inv₀];exact inv_lt_one_of_one_lt₀ h.ht
  have e : z*w.t=1 := inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans h.ht))
  have eq (u b : K) (hu : v u≤1) (hb : v b≤1) (k : b=u*q) :
      red A u*l=3*red A u*r+2*red A b*g :=
    edge (Rescaled.extract h.active model hc e small h.quadratic.le h.linear hu hb k)
      rfl rfl rfl rfl
  have one : v 1≤1 := (map_one _).le
  constructor
  · intro b
    have f := eq 1 q one b (one_mul _).symm
    rwa [red_one,one_mul,mul_one] at f
  intro b
  have iq : v q⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ b
  have f := eq q⁻¹ 1 iq.le one (inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans b))).symm
  rw [red_one,(reads.of_lt iq).2] at f
  linear_combination -f/2

#print axioms edge
#print axioms ninth
#print axioms related
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The actual quartic pole has four distinct responses of the fifth, ninth and linear slots. A fifth remainder strictly larger than the odd target and the ninth coefficient can occur only at an intermediate constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Octic
open Tenth Direction Dilation PencilTwist
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000

open Quartic
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    (h : Growth A Y w o) (model : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1)
include h model hc

def Response (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) (o : K) :=
  let v := A.valuation
  let z := w.t⁻¹
  let d := z*w.c
  let q := z^2*w.c
  let l := 3*red A (Y.coeff 29/o)-8*red A (w.b/o)
  let r := red A (z*w.r/o)
  let g := red A (w.g/o)
  (v d≤1 ∧ l=3*r ∧ g=2*red A d*r) ∨
    (1<v d ∧ v q<1 ∧ l=0 ∧ r=0) ∨
    (v q=1 ∧ r=0 ∧ l=2*red A q*g ∧ v w.r≤v o) ∨
    (1<v q ∧ r=0 ∧ g=0 ∧ v w.r<v o)

omit model hc [Algebra PencilField K] in
theorem reduced_linear :
    let z := w.t⁻¹
    1<A.valuation (z*w.c) → A.valuation (z*w.r)<A.valuation o := by
  intro z f
  have l := h.effect
  rw [show (w.t⁻¹)^2*w.c*w.r=z*w.c*(z*w.r) by unfold z;ring,map_mul] at l
  by_contra! u
  exact l.not_gt (u.trans_lt (lt_mul_of_one_lt_left
    ((A.valuation.pos_iff.mpr h.active.nz).trans_le u) f))

include a in
theorem response : Response A Y w o := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let z := w.t⁻¹
  let d := z*w.c
  let q := z^2*w.c
  let r := red A (z*w.r/o)
  let g := red A (w.g/o)
  let l := 3*red A (Y.coeff 29/o)-8*red A (w.b/o)
  have b := related h model hc
  have e : q=z*d := by unfold d q;ring
  have p := v.pos_iff.mpr h.active.nz
  have nz : v z<1 := by rw [show z=w.t⁻¹ from rfl,map_inv₀];exact inv_lt_one_of_one_lt₀ h.ht
  rcases le_or_gt (v d) 1 with s|s
  · have t : v q<1 := by rw [e];exact Six.small_times _ nz s
    have m : l=3*r+2*red A q*g := b.1 t.le
    rw [(reads.of_lt t).2,mul_zero,zero_mul,add_zero] at m
    have u : v (z*w.r/o)≤1 := by rw [map_div₀,div_le_one₀ p];exact h.linear
    have j : g=2*red A (q*w.r/o) := ninth h model hc a
    rw [show q*w.r/o=d*(z*w.r/o) by unfold q d;ring,red_mul s u,←mul_assoc] at j
    exact .inl ⟨s,m,j⟩
  have t := reduced_linear h s
  have r0 : r=0 := (reads.of_lt (show v (z*w.r/o)<1 by
    rw [map_div₀,div_lt_one₀ p];exact t)).2
  rcases lt_trichotomy (v q) 1 with k|k|k
  · have m : l=3*r+2*red A q*g := b.1 k.le
    rw [r0,(reads.of_lt k).2,mul_zero,mul_zero,zero_mul,zero_add] at m
    exact .inr (.inl ⟨s,k,m,r0⟩)
  · have m : l=3*r+2*red A q*g := b.1 k.le
    rw [r0,mul_zero,zero_add] at m
    have cr : v (q*w.r)≤v o := h.effect
    rw [map_mul,k,one_mul] at cr
    exact .inr (.inr (.inl ⟨k,r0,m,cr⟩))
  have cr : v (q*w.r)≤v o := h.effect
  have sm : v w.r<v o := by
    by_contra! f
    rw [map_mul] at cr
    exact cr.not_gt (f.trans_lt (lt_mul_of_one_lt_left (p.trans_le f) k))
  exact .inr (.inr (.inr ⟨k,r0,b.2 k,sm⟩))

include a in
theorem dominant_fifth (m : max (A.valuation (Y.coeff 29)) (A.valuation w.b)<A.valuation w.g) :
    let z := w.t⁻¹
    let q := z^2*w.c
    1<A.valuation (z*w.c) ∧ A.valuation q<1 ∧
      A.valuation w.g=A.valuation o ∧ A.valuation (q*w.r)=A.valuation o := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  intro z q
  let v := A.valuation
  have a0 := (max_lt_iff.mp m).1
  have b0 := (max_lt_iff.mp m).2
  have u := h.largest
  rw [max_eq_right b0.le,max_eq_right a0.le] at u
  have p := v.pos_iff.mpr h.active.nz
  have lower {x : K} (d : v x<v w.g) : red A (x/o)=0 := by
    apply (reads.of_lt _).2
    rw [map_div₀,div_lt_one₀ p,u];exact d
  have g : red A (w.g/o)≠0 := by
    have e : v (w.g/o)=1 := by rw [map_div₀,←u,div_self p.ne']
    exact fun j => ((red_vanish e.le).mp j).ne e
  have e : v (q*w.r)=v o := h.effect.eq_of_not_lt (fun d => g (by
    rw [ninth h model hc a,lower (d.trans_eq u),mul_zero]))
  rcases response h model hc a with ⟨_,l,r⟩|⟨i,j,_,_⟩|⟨d,_,l,_⟩|⟨_,_,l,_⟩
  · rw [lower a0,lower b0,mul_zero,mul_zero,sub_zero] at l
    have k := (mul_eq_zero.mp l.symm).resolve_left (by norm_num)
    rw [k,mul_zero] at r
    exact False.elim (g r)
  · exact ⟨i,j,u.symm,e⟩
  · rw [lower a0,lower b0,mul_zero,mul_zero,sub_zero] at l
    have j : red A q≠0 := fun b => ((red_vanish d.le).mp b).ne d
    exact False.elim (mul_ne_zero (mul_ne_zero two_ne_zero j) g l.symm)
  exact False.elim (g l)

#print axioms reduced_linear
#print axioms response
#print axioms dominant_fifth
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
