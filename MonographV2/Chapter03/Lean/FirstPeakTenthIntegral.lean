import FirstPeakSixScale
import FirstPeakEdges
import FirstPoleWideScale
import FirstPeakLow

/-! The maximal odd scale omits both low displacements. The cubic pivot vanishes at every ninth-small head. -/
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

theorem small_p (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (b : A.valuation w.b<1) : A.valuation (entry Y w)<1 := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let p := liftTo A (entry Y w) (h.p11 hc)
  let u := shadow A w 0 0 0 0
  have ub : u.b=0 := (red_vanish h.b).mpr b
  have hx : u.x=0 := rfl
  have he : slopeExpr (X^32) u (residue A p)=0 := h.reduced_slope p rfl
  obtain ⟨a,c,_⟩ := Peak.Head.main u 0
  rw [trial,prefix_zero _ u hx] at a c
  change hOf ((X:(ResidueField A)[X])^32) (sectionT (X^32) u)=_ at a
  change (lOf ((X:(ResidueField A)[X])^32) (sectionT (X^32) u)).coeff 3-
    (wOf (X^32) (sectionT (X^32) u)).coeff 2*u.g-
    (wOf (X^32) (sectionT (X^32) u)).coeff 1*u.f=_ at c
  simp only [ub,mul_zero,zero_mul,sub_zero,zero_div,zero_pow (by decide : 3≠0)] at a c
  dsimp only [slopeExpr] at he
  rw [a,c,mul_zero,zero_mul,mul_zero,add_zero,sub_zero] at he
  have hz := sq_eq_zero_iff.mp he
  rw [residue_eq_zero_iff,A.valuation_lt_one_iff] at hz
  exact hz

structure Active (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) (o : K) : Prop where
  nz : o≠0
  small : A.valuation o<1
  largest : A.valuation o=max (A.valuation (Y.coeff 29)) (max (A.valuation w.b)
    (max (A.valuation w.g) (A.valuation (entry Y w))))
  lower : ∀ j : Fin 31, j.val%2=1 → j.val≠29 → A.valuation (Y.coeff j.val)<A.valuation o

theorem choose (h : Passage A.valuation x ρ) (hc : CenteredAtZero A.valuation)
    (b : A.valuation (inputAt x ρ).b<1) (g : A.valuation (inputAt x ρ).g<1) :
    ∃ o, Active A (targetAt x ρ) (inputAt x ρ) o := by
  let v := A.valuation
  let Y := targetAt x ρ
  let w := inputAt x ρ
  have m := h.model hc
  have p : v (entry Y w)<1 := small_p m hc b
  obtain ⟨o,e⟩ := compare5 v (Y.coeff 29) w.b w.g (entry Y w) (entry Y w)
  rw [max_self] at e
  have y : v (Y.coeff 29)≤v o := by rw [e];exact le_max_left _ _
  have pos : 0<v ρ^3*v (parameter K) :=
    mul_pos (pow_pos (v.pos_iff.mpr h.nz) _) (v.pos_iff.mpr (parameter_ne K))
  have k : v (Y.coeff 29)=v ρ^3*v (parameter K) := odd_value h hc 29 (by decide)
  have pn := pos.trans_le (k.symm.trans_le y)
  refine ⟨o,v.pos_iff.mp pn,?_,e,?_⟩
  · rw [e]
    exact max_lt (m.small ⟨29,by decide⟩) (max_lt b (max_lt g p))
  intro j hj hne
  have e' := odd_value h hc j hj
  change v _=v ρ^(32-j.val)*v (parameter K) at e'
  rw [e',show 32-j.val=(29-j.val)+3 by omega,pow_add,mul_assoc]
  have sm := pow_lt_one₀ zero_le h.small (show 29-j.val≠0 by omega)
  exact (mul_lt_of_lt_one_left pos sm).trans_le (k.symm.trans_le y)

#print axioms small_p
#print axioms choose
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The actual scaled source has the complete even and odd coefficient bounds required for the three upper projections. -/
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

open Quartic
variable (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)

include h in
omit [Algebra PencilField K] in
theorem top :
    let T := sectionT Y w
    Top T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) w.t w.c w.s w.r := by
  let T := sectionT Y w
  let W := wOf Y T
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  obtain ⟨a,b,c,_⟩ := SecondPole.three_low_slots h.center ok.cent ok.L7 ok.P10 h9
    w.t w.c w.s w.r
  have zero (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9) :
      (Y%ₘdFactor T W w.t w.c w.s w.r).coeff i=0 := h.high_zero i hi
  rw [zero 11 (by decide)] at a
  rw [zero 10 (by decide)] at b
  rw [zero 9 (by decide)] at c
  exact ⟨a,b,c⟩

include m h in
omit [Algebra PencilField K] in
theorem targetGood : (parityGrade A.valuation (A.valuation o)).Good Y := by
  let v := A.valuation
  let g := parityGrade v (v o)
  have y : v (Y.coeff 29)≤v o := by rw [m.largest];exact le_max_left _ _
  have a : g.Good Y := by
    intro i
    change v (Y.coeff i)≤1 ∧ (i%2=1 → v (Y.coeff i)≤v o)
    by_cases k : i<31
    · refine ⟨(h.small ⟨i,k⟩).le,?_⟩
      intro j
      by_cases l : i=29
      · subst i;exact y
      exact (m.lower ⟨i,k⟩ j l).le
    by_cases q : i=32
    · subst i;rw [h.center.top,map_one]
      exact ⟨le_rfl,fun z => False.elim (by omega)⟩
    have q0 : Y.coeff i=0 := by
      by_cases j : i=31
      · subst i;exact h.center.prev (by decide)
      exact coeff_eq_zero_above h.center.degree.le (by omega)
    rw [q0,map_zero]
    exact ⟨zero_le,fun _ => zero_le⟩
  exact a

include m h hc

theorem graded :
    let T := sectionT Y w
    Integral A.valuation (A.valuation o)
      T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) := by
  let v := A.valuation
  let g := parityGrade v (v o)
  have e := m.largest.ge
  simp only [max_le_iff] at e
  obtain ⟨_,b,u,p⟩ := e
  have a := targetGood m h
  have rat0 (q : ℚ) : g.pure 0 (algebraMap ℚ K q) := by
    have j := hc.bound (C (algebraMap ℚ (L 31) q))
    have eq : baseMap K (C (algebraMap ℚ (L 31) q))=algebraMap ℚ K q :=
      DFunLike.congr_fun (Subsingleton.elim ((baseMap K).comp (C.comp (algebraMap ℚ (L 31))))
        (algebraMap ℚ K)) q
    rw [eq] at j
    exact ⟨j,fun he => False.elim (by omega)⟩
  have t : g.Good (sectionT Y w) := from_p11 g rat0 h.center a w
    ⟨h.a,fun he => False.elim (by omega)⟩ ⟨h.b,fun _ => b⟩
    ⟨h.d,fun he => False.elim (by omega)⟩ ⟨h.f,fun he => False.elim (by omega)⟩
    ⟨h.g,fun _ => u⟩ ⟨h.p11 hc,fun _ => p⟩
  have ht := section_center Y w
  obtain ⟨v0,p0,w0,l0⟩ := finite_high_graded_div g h.center ht a t
  exact ⟨t,v0,w0,l0,p0,(g.good_div_mod Y _ a t ht.monic (by rw [ht.degree])).2⟩

theorem larger (large : max 1 (A.valuation w.t)<size A.valuation w.s w.r) :
    let v := A.valuation
    let W := secW Y w
    max 1 (v w.t)<v w.s ∧ v w.r≤v o ∧ v w.c≤v w.s ∧
      v (2*w.c-W.coeff 2*w.s)≤max 1 (v w.t) ∧ v (W.coeff 1)<v o := by
  have rows := top h
  have k := graded m h hc
  have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have p := A.valuation.pos_iff.mpr m.nz
  dsimp only
  rcases le_or_gt (A.valuation w.t) 1 with t|t
  · rw [max_eq_left t] at large ⊢
    obtain ⟨s,_,c,e,q⟩ := rows.first_bounds k two t large
    have r := rows.first_odd k two s (t.trans s.le) c
    refine ⟨s,r,c,e,?_⟩
    rw [map_mul] at q
    by_contra! b
    have y := mul_lt_mul_of_pos_right s (p.trans_le b)
    rw [one_mul] at y
    exact q.not_gt (b.trans_lt y)
  rw [max_eq_right t.le] at large ⊢
  exact rows.sharp k p two t large

theorem small_odd_slot (ht : A.valuation w.t≤1) (pole : 1<size A.valuation w.s w.r)
    (i : ℕ) (hi : i=5 ∨ i=3) :
    let T := sectionT Y w
    A.valuation (w.s*((lOf Y T).coeff i-(if i=3 then (pOf Y T).coeff 11 else 0)))≤A.valuation o := by
  let v := A.valuation
  let U := v o
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let g := parityGrade v U
  let u := W.coeff 2 / 2
  let d := w.c-u*w.s
  have hk : 2*u=W.coeff 2 := by unfold u;ring
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have hV : Centered V 8 := v_top h.center ok.cent
  have hW : Centered W 4 := w_top h.center ok.cent
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound h.center ok.cent))
      ok.L7 (by decide)
  have j := graded m h hc
  obtain ⟨hs,_,lc,hd,hw⟩ := (top h).first_bounds j two ht pole
  have hr := (top h).first_odd j two hs (ht.trans hs.le) lc
  obtain ⟨t0,v0,w0,l0,p0,o0⟩ := j
  have half {z : K} (hz : v (2*z)≤1) : v z≤1 := by rwa [map_mul,two,one_mul] at hz
  have hh : v u≤1 := half (by rw [hk];exact (w0 2).1)
  have hd' : v d≤1 := by
    apply half
    rw [show 2*d=2*w.c-W.coeff 2*w.s by unfold d;rw [←hk];ring]
    exact hd
  obtain ⟨a,b⟩ := bounded_parts v U T V W L P (Y%ₘT) w.t d w.r u
    t0 v0 w0 l0 p0 o0 m.small.le ht hd' hr hh
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  have cutEq : cut V i (Y%ₘsecD Y w)=0 := h.projected i (by omega)
  have eq := (SecondPole.three_low_slots h.center ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r).2.2.2
  have split := split_remainder T V W L P (Y%ₘT) (Y%ₘsecD Y w) w.t w.c w.s w.r u eq
  dsimp only at split
  have he : 4 < i ∨ i=3 := by omega
  rw [split,cut_sub,cut_add,cut_add,cut_scale,cut_scale,cut_scale,
    cut_axis _ _ he,mul_zero,sub_zero] at cutEq
  have hcol := bound_column v U w.s _ _ _ i (bounded_cut v U V _ i v0 a)
    (bounded_cut v U V _ i v0 b) hs cutEq.symm
  change g.pure i (w.s*cut V i (squarePart T V W P w.t d w.r u)) at hcol
  rw [cut_square _ _ _ _ _ _ _ _ _ hT hV hW hL hk i he] at hcol
  have hmul : v (w.s*W.coeff 1*V.coeff (i-1)) ≤U := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (v0 _).1).trans hw
  have out := v.map_add_le (hcol.2 (by omega)) hmul
  change v (w.s*(L.coeff i-(if i=3 then P.coeff 11 else 0)))≤U
  rw [←Valuation.map_neg,show -(w.s*(L.coeff i-(if i=3 then P.coeff 11 else 0)))=
    w.s*((if i=3 then P.coeff 11 else 0)-L.coeff i-W.coeff 1*V.coeff (i-1))+
      w.s*W.coeff 1*V.coeff (i-1) by ring]
  exact out

theorem larger_bounded (ht : A.valuation w.t≤1) (pole : 1<size A.valuation w.s w.r) :
    let v := A.valuation
    v ((secW Y w).coeff 1)<v o ∧ v w.g<v o ∧ v (Constant.J Y w-entry Y w)<v o := by
  let v := A.valuation
  have a := small_odd_slot m h hc ht pole 5 (by decide)
  have b := small_odd_slot m h hc ht pole 3 (by decide)
  have ok := sectionT_ok h.center w
  simp only [ite_eq_right (by decide : (5:ℕ)≠3),sub_zero,ok.L5] at a
  change v (w.s*((lOf Y (sectionT Y w)).coeff 3-entry Y w))≤v o at b
  obtain ⟨s,_,_,_,e⟩ := larger m h hc (by rw [max_eq_left ht];exact pole)
  rw [max_eq_left ht] at s
  have strict {z : K} (t : v (w.s*z)≤v o) : v z<v o := by
    by_contra! y
    rw [map_mul] at t
    have r := mul_lt_mul_of_pos_right s ((v.pos_iff.mpr m.nz).trans_le y)
    rw [one_mul] at r
    exact t.not_gt (y.trans_lt r)
  have g := strict a
  have l := strict b
  have u : v ((secW Y w).coeff 2*w.g)<v o := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ((graded m h hc).w 2).1).trans_lt g
  have t : v ((secW Y w).coeff 1*w.f)<v o := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le h.f).trans_lt e
  refine ⟨e,g,?_⟩
  rw [Constant.J,entry,show (lOf Y (sectionT Y w)).coeff 3-(secW Y w).coeff 2*w.g-
    (secW Y w).coeff 1*w.f-(pOf Y (sectionT Y w)).coeff 11=
    ((lOf Y (sectionT Y w)).coeff 3-(pOf Y (sectionT Y w)).coeff 11)-
    (secW Y w).coeff 2*w.g-(secW Y w).coeff 1*w.f by ring]
  exact v.map_sub_lt (v.map_sub_lt l u) t

#print axioms small_odd_slot
#print axioms larger_bounded
#print axioms top
#print axioms graded
#print axioms larger
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
