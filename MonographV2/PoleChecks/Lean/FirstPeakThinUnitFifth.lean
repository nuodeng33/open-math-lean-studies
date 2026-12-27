import FirstPeakThinUnitFinish
import FirstPeakFifthRatio
import FirstPeakFifth

/-! The same obstruction applies if the sixth and fifth slots are both units. Use ordinary reduction for this case, since the fifth slot survives at order zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open Dilation
namespace UnitPhase
open Tenth Source.Calc RatJet
variable {K : Type} [Field K] [CharZero K]

theorem first_two (w : RowInput K) (ha : w.a=0) (hb : w.b=0)
    (hx : w.x=0) (hu : w.u=0) :
    let d := trial (X^32) w 0
    3*d.V.coeff 1= -2*w.g ∧ 3*d.V.coeff 2= -2*w.f := by
  let x := Small.word w
  have hz : x 0^(0+1)=0 := by change (0:K)^(0+1)=0;simp
  have r : Small.data x=w := Small.recorded w ha hb hx hu
  have m : (trial (X^32) w 0).V=Source.Calc.poly x Small.V := by
    rw [trial,prefix_zero _ w hx,Division.V]
    change vOf (X^32) (sectionT (X^32) w)=_
    rw [←Small.target x,←r,Small.section_eq x hz,Small.v_eq x hz]
  have p := Expr.eq_of_agrees x hz (by decide +kernel :
      Expr.agrees 0 (num 3*slot Small.V 1) ((Small.Z-num 2)*Small.u 6)=true)
  have u := Expr.eq_of_agrees x hz (by decide +kernel :
      Expr.agrees 0 (num 3*slot Small.V 2) ((Small.Z-num 2)*Small.u 1)=true)
  dsimp only
  rw [m]
  simp only [Expr.read_mul,Expr.read_sub,num_read,
    slot_read,Small.zero_read,Small.var_read _ (by decide : 6<42),
    Small.var_read _ (by decide : 1<42),map_ofNat,zero_sub] at p u
  exact ⟨p,u⟩

theorem residue_fifth (w : RowInput K) (ha : w.a=0) (hb : w.b=0)
    (hx : w.x=0) (hu : w.u=0) (hs : w.s=0) (hr : w.r=0) (hf : w.f=1) :
    let d := trial (X^32) w 0
    d.N= -2*w.g/3 ∧ d.J=0 ∧ mix d 0 0= -4*w.g/3 := by
  let d := trial (X^32) w 0
  have t : Centered ((X:K[X])^32) 32 := by
    rw [←Small.target (Small.word w)]
    exact Source.Calc.centered _ (by decide) Small.topY
  obtain ⟨h,j,n⟩ := Peak.Head.main w 0
  obtain ⟨a,b,k,l⟩ := Peak.Head.edges w 0
  rw [ha] at h j n a k
  rw [hb] at h j n b l
  rw [hf] at n
  simp only [zero_pow (by decide : 3≠0),zero_pow (by decide : 5≠0),zero_pow (by decide : 2≠0),
    zero_mul,mul_zero,zero_div,sub_zero,add_zero,zero_sub,mul_one] at h j n a b k l
  have l0 : d.l=0 := l
  have m := mixed_zero (sound t w 0) hs hr a (show d.B=2*d.l by rw [l0,mul_zero];exact b)
    hf k j h rfl (by rw [l0];norm_num)
  obtain ⟨i,u⟩ := first_two w ha hb hx hu
  change 3*d.V.coeff 1= -2*w.g at i
  change 3*d.V.coeff 2= -2*w.f at u
  rw [hf] at u
  rw [l0,zero_mul,sub_zero,show d.G=w.g from rfl] at m
  exact ⟨by convert n using 1;ring,j,by linear_combination m+i/3+w.g*u/3⟩

variable [Algebra PencilField K] {A : ValuationSubring K} {Y : K[X]} {w : RowInput K}
    (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1) (b : A.valuation w.b<1) (f : w.f=1) (g : A.valuation w.g=1)
include h hc a b f
theorem ordinary [CharZero (ResidueField A)] (d : Base A Y w 1) : Limits A Y w 1 := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let z := w.t⁻¹
  let q := z^2*w.c
  let x := z*w.s
  let r := z*w.r
  let D := Thin.input Y w z
  let v := shadow A w 0 0 0 0
  let T := trial (X^32) v 0
  have rr : A.valuation r<1 := d.r.trans_eq (map_one _)
  let l := liftTo A z d.z.le
  let u := liftTo A q d.q.le
  let s := liftTo A x d.x.le
  let t := liftTo A r rr.le
  let y := h.overW 0 0 s t
  let p := liftTo A (entry Y w) (h.p11 hc)
  let B := trial h.overY y p
  have up : B.transport A.subtype=D := by
    have k := trial_map (rat A.subtype) h.overY_top y p
    change B.transport A.subtype=trial (h.overY.map A.subtype)
      (mapInput (rat A.subtype) y) (entry Y w) at k
    unfold y at k
    rw [h.overY_up,h.overW_up] at k
    exact k
  have p0 := (reads.of_lt (h.prefix_small hc a b)).2
  have down : B.transport (residue A)=T := by
    have k := trial_map (rat (residue A)) h.overY_top y p
    change B.transport (residue A)=trial (h.overY.map (residue A))
      (mapInput (rat (residue A)) y) (residue A p) at k
    unfold y at k
    rw [h.overY_down,h.overW_down,←red_of] at k
    have m : shadow A w (0:A) (0:A) s t=v := by
      change shadow A w 0 0 x r=shadow A w 0 0 0 0
      have ax : red A x=0 := (reads.of_lt d.x).2
      simp only [shadow,ax,(reads.of_lt rr).2,red_zero]
    rw [m,show red A (p:K)=0 from p0] at k
    exact k
  have obs (i : Fin 4) : reads A (signal D z q i) (signal T 0 0 i) := by
    have r0 : residue A l=0 := (red_of l).symm.trans (reads.of_lt d.z).2
    have q0 : residue A u=0 := (red_of u).symm.trans (reads.of_lt d.q).2
    have k := read_scalar (signal B l u i)
    change reads A (A.subtype (signal B l u i)) (residue A (signal B l u i)) at k
    rw [←signal_map A.subtype B h.overY_top (prefix_top _ _ _),
      ←signal_map (residue A) B h.overY_top (prefix_top _ _ _),up,down,r0,q0] at k
    exact k
  have vf : v.f=1 := by change red A w.f=1;rw [f,red_one]
  obtain ⟨n,j,m⟩ := residue_fifth v (reads.of_lt a).2 (reads.of_lt b).2 rfl rfl
    (red_zero A) (red_zero A) vf
  have n0 : reads A (D.N) T.N := obs 0
  have m0 : reads A (mix D z q) (mix T 0 0) := obs 3
  have j0 := (h.read_auxiliary hc).2.1
  rw [p0] at j0
  rw [show T.N= -2*v.g/3 from n] at n0
  rw [show mix T 0 0= -4*v.g/3 from m] at m0
  rw [show (trial (X^32) (shadow A w 0 0 0 0) 0).J=0 from j] at j0
  exact ⟨by rw [div_one,div_one];exact n0,by rw [div_one];exact j0,(obs 1).1,
    by rw [div_one];exact (obs 2).1,by rw [div_one,div_one];exact m0⟩

include g
theorem common : Base A Y w 1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have t := h.fifth hc a b g
  obtain ⟨q,x,r⟩ := Wide.fifth h hc t a b g
  obtain ⟨u,v⟩ := Wide.pairs h hc a b g t
  rw [f,red_one] at u
  let z := w.t⁻¹
  have nz : w.s≠0 := by
    intro e
    rw [e,mul_zero,mul_zero] at u
    exact zero_ne_one ((red_zero A).symm.trans u.2)
  refine ⟨h,f,one_ne_zero,(map_one _).le,A.valuation.pos_iff.mp (zero_lt_one.trans t),
    nz,?_,x,q,r.trans_eq (map_one _).symm,(h.prefix_small hc a b).trans_eq (map_one _).symm,
    ?_,?_,?_,?_⟩
  · rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ t
  · rw [map_one,g,max_eq_right (h.small ⟨29,by decide⟩).le]
  · rw [show 2*(z^2*w.c)*w.s=2*(z*w.c)*(z*w.s) by ring]
    exact u
  · rw [map_one,show 2*(z^2*w.c)*w.r=2*(z*w.c)*(z*w.r) by ring]
    have y := v.sub (reads.of_le h.g)
    rw [sub_self] at y
    exact (red_vanish y.1).mp y.2
  dsimp only
  rw [map_one]
  obtain ⟨e,i,j,k,l,m⟩ := h.all_integral hc
  have bound {P : K[X]} (s : ∀ i, A.valuation (P.coeff i)≤1) :
      (parityGrade A.valuation 1).Good P := fun i => ⟨s i,fun _ => s i⟩
  exact ⟨bound e,bound i,bound j,bound k,bound l,bound m⟩

theorem no_tie {ρ : K}
    (labels : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*GeometricMass.target K dst₁ i)
    (hr : A.valuation ρ<1) : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have m := common h hc a b f g
  exact saturated hc labels hr m (g.trans (map_one _).symm) (ordinary h hc a b f m)

#print axioms first_two
#print axioms residue_fifth
#print axioms ordinary
#print axioms common
#print axioms no_tie
end UnitPhase
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
