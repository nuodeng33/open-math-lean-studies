import FirstPeakTenthLift
import FirstPeakTenthOrder
import FirstPeakTenthIntegral
import FirstPeakTenthPhysical

/-! An odd equation with a nonzero value specializes after division by the original odd scale. Its derivative is detected in the residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    [Algebra ℚ A] [CharZero (ResidueField A)]
local instance : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _

omit [CharZero K] [Algebra ℚ A] [CharZero (ResidueField A)] in
theorem odd_divide (P : A[X]) (z : A) (hz : residue A z=0)
    (h : P.eval 0=0) :
    ∃ b : A, P.eval z=z*b ∧ jet (residue A) P=DualNumber.eps*toDual A b := by
  have eq : P=X*P.divX := by
    have c : P.coeff 0=0 := by rw [coeff_zero_eq_eval_zero,h]
    rw [mul_comm]
    simpa only [c,map_zero,add_zero] using (divX_mul_X_add P).symm
  have k : residue A (P.divX.eval z)=residue A (P.divX.coeff 0) := by
    rw [←eval_map_apply,hz,←coeff_zero_eq_eval_zero,coeff_map]
  refine ⟨P.divX.eval z,?_,?_⟩
  · conv => lhs;rw [eq,eval_mul,eval_X]
  conv => lhs;rw [eq,_root_.map_mul]
  rw [Direction.jet_X]
  have e := congrArg (jet (residue A)) (divX_mul_X_add P.divX).symm
  rw [_root_.map_add,_root_.map_mul,Direction.jet_X,jet_const] at e
  rw [e,mul_add,←mul_assoc,mul_comm (DualNumber.eps : DualNumber (ResidueField A)) _,
    mul_assoc,DualNumber.eps_mul_eps,mul_zero,zero_add]
  change _=DualNumber.eps*algebraMap (ResidueField A) (DualNumber (ResidueField A))
    (residue A (P.divX.eval z))
  rw [k]

theorem differentiated (mode : Bool) (u : Fin 31 → A) (v : RowInput A) (p z : A)
    (nz : z≠0) (hz : A.valuation z<1) (i : Fin 11) (hi : i.val≤1) (x : ResidueField A)
    (e : family mode (toDual A ∘ u) (mapInput (rat (toDual A)) v) 0
      (toDual A p) (DualNumber.eps : DualNumber (ResidueField A)) i=
        line _*embed _ x) :
    reads A (family mode (A.subtype ∘ u) (mapInput (rat A.subtype) v) 0 (p:K) (z:K) i/(z:K)) x := by
  let F := liftFamily mode u v 0 p i
  let Y := A.subtype ∘ u
  let w := mapInput (rat A.subtype) v
  have up (t : A) :
      A.subtype (F.eval t)=family mode Y w 0 (p:K) (t:K) i := by
    have r := family_map (rat A.subtype) mode u v 0 p t i
    rw [map_zero] at r
    rw [show F=liftFamily mode u v 0 p i by rfl,specialization]
    exact r.symm
  have zero : F.eval 0=0 := by
    apply A.subtype_injective
    have s := Direction.signed mode Y w 0 (p:K) 0 i
    rw [Source.sign,ite_eq_right (by omega),neg_zero,neg_one_mul] at s
    rw [up]
    have n : family mode Y w 0 (p:K) 0 i=0 := by linear_combination s/2
    change family mode Y w 0 (p:K) (A.subtype 0) i=A.subtype 0
    rw [map_zero]
    exact n
  have q : residue A z=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact hz
  obtain ⟨b,f,k⟩ := odd_divide F z q zero
  unfold F at k
  rw [universal mode u v 0 p (jet (residue A)) (toDual A) (jet_const _),Direction.jet_X,map_zero,e] at k
  have y : residue A b=x := by
    apply sub_eq_zero.mp
    apply detect
    rw [map_sub,mul_sub,sub_eq_zero]
    exact k.symm
  have nonzero : A.subtype z≠0 := (map_ne_zero_iff _ A.subtype_injective).mpr nz
  change reads A (family mode Y w 0 (p:K) (z:K) i/A.subtype z) x
  rw [←up,f,_root_.map_mul,mul_div_cancel_left₀ _ nonzero,←y]
  exact read_scalar b


variable [Algebra PencilField K] {Y : K[X]} {w : RowInput K} {o : K}

omit [Algebra ℚ A] in
theorem read_j (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation) :
    let q := pointed A w o
    let σ := red A (Y.coeff 29/o)
    let x := red A (entry Y w/o)
    reads A (Constant.J Y w/o) (J q.a σ q.b q.d x) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let q := pointed A w o
  let σ := red A (Y.coeff 29/o)
  let x := red A (entry Y w/o)
  obtain ⟨_,b,g,p⟩ := sizes m
  let z := liftTo A o m.small.le
  let u := liftTo A (entry Y w/o) p
  let v : RowInput A :=
    ⟨liftTo A w.a h.a,liftTo A _ b,liftTo A w.d h.d,liftTo A w.f h.f,
      liftTo A _ g,0,0,0,0,0,0⟩
  have up : vary (mapInput (rat A.subtype) v) (z:K)=stub w 0 0 0 0 := by
    change (⟨w.a,o*(w.b/o),w.d,w.f,o*(w.g/o),0,A.subtype 0,0,A.subtype 0,
      A.subtype 0,o*A.subtype 0⟩ : RowInput K)=_
    rw [mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,map_zero,mul_zero]
    rfl
  have un : z≠0 := fun k => m.nz (congrArg (fun t : A => (t:K)) k)
  let j := embed (ResidueField A)
  let l := line (ResidueField A)
  have dd (k : K) (r : A.valuation k≤1) : toDual A (liftTo A k r)=j (red A k) :=
    congrArg j (red_of (liftTo A k r)).symm
  have down : vary (mapInput (rat (toDual A)) v) l=Head.raw (headWord q.a σ q.b q.d q.f q.g x) := by
    change (⟨toDual A (liftTo A w.a h.a),l*toDual A (liftTo A _ b),
      toDual A (liftTo A w.d h.d),toDual A (liftTo A w.f h.f),
      l*toDual A (liftTo A _ g),0,toDual A 0,0,toDual A 0,toDual A 0,
      l*toDual A 0⟩ : RowInput (DualNumber (ResidueField A)))=_
    simp only [dd,map_zero,mul_zero]
    rfl
  have y : toDual A ∘ lifted h m=single (j σ) := by
    have e : toDual A ∘ lifted h m=j ∘ single σ := by
      change _=j ∘ single (red A (Y.coeff 29/o))
      rw [←lifted_down m h]
      rfl
    rw [e]
    funext i
    by_cases eq29 : i.val=29 <;> simp [single,eq29]
  have e : family true (toDual A ∘ lifted h m) (mapInput (rat (toDual A)) v) 0
      (toDual A u) l 0=l*j (J q.a σ q.b q.d x) := by
    rw [Direction.family,y,square_label,down,show toDual A u=j x from dd _ p]
    change (point q σ x).J-0*(point q σ x).N=_
    rw [zero_mul,sub_zero]
    exact (recover q σ x).2.1
  have eq : family true (A.subtype ∘ lifted h m) (mapInput (rat A.subtype) v)
      0 (u:K) (z:K) 0=Constant.J Y w := by
    rw [Direction.family,show NormalB.target (labels (A.subtype ∘ lifted h m) (z:K))=Y from
      lifted_up m h,up,show (z:K)*(u:K)=entry Y w from mul_div_cancel₀ _ m.nz]
    let d := trial Y (stub w 0 0 0 0) (entry Y w)
    change d.J-0*d.N=_
    rw [zero_mul,sub_zero]
    unfold d
    rw [trial,original_prefix h.center]
    rfl
  have take := differentiated true (lifted h m) v u z un m.small 0 (by decide) _ e
  rw [eq] at take
  exact take

#print axioms read_j
#print axioms odd_divide
#print axioms differentiated
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! For a bounded quartic at the tenth head, both scaled displacements are bounded even when the fifth remainder is small. -/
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

variable [CharZero (ResidueField A)] (m : Active A Y w o)
    (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
include m h hc

theorem no_large (a : w.a=1) (sg : 45*red A w.d^2-30*red A w.d+47≠0)
    (hW : A.valuation ((secW Y w).coeff 1)<A.valuation o)
    (hg : A.valuation w.g<A.valuation o)
    (hj : A.valuation (Constant.J Y w-entry Y w)<A.valuation o) : False := by
  let z := pointed A w o
  let σ := red A (Y.coeff 29/o)
  let p := red A (entry Y w/o)
  have po := A.valuation.pos_iff.mpr m.nz
  have r := read_j m h hc
  have one : z.a=1 := by change red A w.a=1;rw [a,red_one]
  dsimp only at r
  rw [one] at r
  obtain ⟨u,b,g,f⟩ := sizes m
  have t : J 1 σ z.b z.d p=p := by
    rw [←r.2]
    apply (red_congr r.1 f).mpr
    rw [←sub_div,map_div₀,div_lt_one₀ po]
    exact hj
  have l : σ=3*(3*σ-8*z.b) := by
    have y := ((reads.of_le b).twice.add (reads.of_le b)).sub (reads.of_le u)
    have e : 2*(w.b/o)+w.b/o-Y.coeff 29/o=(secW Y w).coeff 1/o := by
      rw [secW,(actual_second_H_constant h.center w).2.2.2.1]
      ring
    rw [e] at y
    have v := y.2.symm.trans ((red_vanish y.1).mpr
      (by rw [map_div₀,div_lt_one₀ po];exact hW))
    change 2*z.b+z.b-σ=0 at v
    linear_combination 8*v
  exact large_shift (independent_head m h hc a) sg l
    ((red_vanish g).mpr (by rw [map_div₀,div_lt_one₀ po];exact hg)) t

omit m h hc [CharZero (ResidueField A)] in
theorem ten_small {q : FirstPlaces} {σ : FirstEmb K} (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)
    (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1)
    (t : A.valuation (inputAt (original K σ) ρ).t≤1) :
    let w := inputAt (original K σ) ρ
    A.valuation w.s≤1 ∧ A.valuation w.r≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let w := inputAt (original K σ) ρ
  obtain ⟨o,m⟩ := choose h hc b g
  have u := h.model hc
  have small : size A.valuation w.s w.r≤1 := by
    by_contra! p
    obtain ⟨j,k,l⟩ := larger_bounded m u hc t p
    exact no_large m u hc a (fixed hs ho a u.d).1 j k l
  exact max_le_iff.mp small

#print axioms no_large
#print axioms ten_small
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
