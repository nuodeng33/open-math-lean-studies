import FirstPeakTenthShift
import FirstPoleWideMixed

/-! The two actual odd equations when the quadratic shift grows faster than an unbounded quartic. The argument uses the original odd residue only at the last sign test. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction Quartic
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}
    (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (pole : 1<A.valuation w.t) (fast : A.valuation w.t<size A.valuation w.s w.r)

include h in
omit [Algebra PencilField K] in
theorem fast_equation (tn : w.t≠0) (sn : w.s≠0) (i : ℕ) (hi : 4< i ∨ i=3) :
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    mainEq V W L P (reducedBase T V W L P (Y%ₘT) w.t w.c w.s w.r)
      (reducedSlope T V W L P w.t w.c w.s w.r) (W.coeff 2/2) w.r (w.t/w.s) (w.t^2/w.s) i := by
  intro T V W L P
  let a := W.coeff 2/2
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have d : T=L+V*W := (modByMonic_add_div _ _).symm
  have l : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound h.center ok.cent))
      ok.L7 (by decide)
  apply Quartic.equation T V W L P (Y%ₘT) w.t w.t⁻¹ w.s (w.t⁻¹*(w.c-a*w.s)) w.r a
    (inv_mul_cancel₀ tn) sn d (v_top h.center ok.cent) (w_top h.center ok.cent) l
    (mul_div_cancel₀ _ two_ne_zero) i (by omega)
  rw [mul_inv_cancel_left₀ tn]
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  have q : cut V i (Y%ₘsecD Y w)=0 := by
    by_cases v : i=8
    · subst i
      rw [cut,show V.coeff 8=1 from (v_top h.center ok.cent).top,mul_one,sub_self]
    by_cases e : i<12
    · exact h.projected i (by omega)
    have hv : Centered V 8 := v_top h.center ok.cent
    have ht := secD_center h.center w
    have hr : (Y%ₘsecD Y w).natDegree<12 :=
      rem_bound ht.monic ht.degree (by decide)
    rw [cut,coeff_eq_zero_above hv.degree.le (by omega : 8< i),
      coeff_eq_zero_of_natDegree_lt (hr.trans_le (by omega)),mul_zero,sub_zero]
  have eq := (SecondPole.three_low_slots h.center ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r).2.2.2
  have split := split_remainder T V W L P (Y%ₘT) (Y%ₘsecD Y w) w.t w.c w.s w.r a eq
  dsimp only at split
  rw [split] at q
  exact q

include m h hc pole fast

theorem fast_slots :
    let v := A.valuation
    let T := sectionT Y w
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    v (w.t^2/w.s)≤1 ∧ red A w.f= -3*red A (w.t^2/w.s) ∧
      v (W.coeff 1)<v o ∧ v (L.coeff 5)<v o ∧ v (L.coeff 3-P.coeff 11)<v o := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let R := reducedBase T V W L P (Y%ₘT) w.t w.c w.s w.r
  let S := reducedSlope T V W L P w.t w.c w.s w.r
  let Z := w.t/w.s
  let U := w.t^2/w.s
  let u := W.coeff 2/2
  let g := parityGrade v (v o)
  have a : Integral v (v o) T V W L P (Y%ₘT) := graded m h hc
  have hw : Centered W 4 := w_top h.center (section_center _ _)
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have op := v.pos_iff.mpr m.nz
  obtain ⟨hs,hr,_,d,wl⟩ := (top h).sharp a op two pole fast
  have tn : w.t≠0 := v.pos_iff.mp (zero_lt_one.trans pole)
  have sp := zero_lt_one.trans (pole.trans hs)
  have sn : w.s≠0 := v.pos_iff.mp sp
  have hZ : v Z<1 := by unfold Z;rw [map_div₀];exact (div_lt_one₀ sp).mpr hs
  have hh : v u≤1 := by rw [show u=W.coeff 2/2 from rfl,map_div₀,two,div_one];exact (a.w 2).1
  have hd : v (w.t⁻¹*(w.c-u*w.s))≤1 := by
    have hk : 2*u=W.coeff 2 := mul_div_cancel₀ _ two_ne_zero
    have small : v (w.c-u*w.s)≤v w.t := by
      have eq : 2*(w.c-u*w.s)=2*w.c-W.coeff 2*w.s := by rw [mul_sub,←mul_assoc,hk]
      have bd : v (2*(w.c-u*w.s))≤v w.t := by rw [eq];exact d
      rwa [map_mul,two,one_mul] at bd
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_left small zero_le).trans ?_
    rw [←map_mul,inv_mul_cancel₀ tn,map_one]
  have z : v w.t⁻¹≤1 := by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ pole).le
  have r0 : v (w.t⁻¹*w.r)≤v o := by rw [map_mul];exact (mul_le_of_le_one_left zero_le z).trans hr
  have parts : g.Good R ∧ g.Good S := a.layers m.small.le z hd r0 hh
  obtain ⟨rb,sb⟩ := parts
  have e : mainEq V W L P R S u w.r Z U 6 := fast_equation h tn sn 6 (by decide)
  unfold mainEq at e
  rw [ite_eq_right (by decide : (6:ℕ)≠3),sub_zero,ite_eq_right (by decide : (6:ℕ)≠3),mul_zero,sub_zero,
    show W.coeff (6-1)=0 from coeff_eq_zero_above hw.degree.le (by decide),
    mul_zero,sub_zero,(axis_slots (V:=V) hw u).1,mul_one] at e
  have y : v (W.coeff 1*V.coeff (6-1))<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (a.v0 _).1).trans_lt (wl.trans_le m.small.le)
  have j : g.Good (W*W) := g.good_mul a.w a.w
  have r : v (cut V 6 R)≤1 := (bounded_cut _ _ V R 6 a.v0 rb).1
  have s : v (cut V 6 S)≤1 := (bounded_cut _ _ V S 6 a.v0 sb).1
  have k : v (cut V 6 (W*W))≤1 := (bounded_cut _ _ V (W*W) 6 a.v0 j).1
  obtain ⟨bound,eq⟩ := base_pivot (reads.of_le (a.l 6).1) y r s k hZ e
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have four : v 4=1 := by simpa using hc.integer_unit 4 (by decide)
  have small (i : ℕ) (hi : i=5 ∨ i=3) :
      v (L.coeff i-(if i=3 then P.coeff 11 else 0))<v o := by
    have f : mainEq V W L P R S u w.r Z U i := fast_equation h tn sn i (by omega)
    exact small_pair (h:=u) op hZ bound hw three four hr wl a.v0 a.w rb sb hi f
  have f5 := small 5 (by decide)
  rw [ite_eq_right (by decide : (5:ℕ)≠3),sub_zero] at f5
  have L6 : L.coeff 6=w.f := (sectionT_ok h.center w).L6
  rw [L6] at eq
  exact ⟨bound,eq,wl,f5,small 3 (by decide)⟩

theorem fast_direction :
    let v := A.valuation
    v ((secW Y w).coeff 1)<v o ∧ v w.g<v o ∧ v (Constant.J Y w-entry Y w)<v o := by
  let v := A.valuation
  obtain ⟨_,_,e,g,l⟩ := fast_slots m h hc pole fast
  rw [(sectionT_ok h.center w).L5] at g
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

omit m h hc pole fast in
theorem no_fast {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (ho : Odd (firstInertia q)) (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)
    (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1)
    (t : 1<A.valuation (inputAt (original K σ) ρ).t) :
    let w := inputAt (original K σ) ρ
    size A.valuation w.s w.r≤A.valuation w.t := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨o,m⟩ := choose h hc b g
  have u := h.model hc
  dsimp only
  by_contra! p
  obtain ⟨j,k,l⟩ := fast_direction m u hc t p
  exact no_large m u hc a (fixed hs ho a u.d).1 j k l

#print axioms fast_equation
#print axioms fast_slots
#print axioms fast_direction
#print axioms no_fast
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
