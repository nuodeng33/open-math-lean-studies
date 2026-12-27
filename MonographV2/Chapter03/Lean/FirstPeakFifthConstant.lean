import FirstPeakTrace

/-! A fifth pivot cannot coexist with a constant pole when the quartic
slot is integral. The obstruction is supplied by slopes 10, 7 and 6. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open IsLocalRing Tail MF25.ReflectionSixthPacket Source
noncomputable section
set_option maxHeartbeats 2250000
set_option maxRecDepth 32000
variable {K : Type} [Field K] [CharZero K]

theorem small_slope_forces (w : RowInput K) (ha : w.a=0) (hb : w.b=0) (hx : w.x=0) (hu : w.u=0)
    (e : ∀ i : ℕ, i=10 ∨ i=7 ∨ i=6 → coefficient (trial (X^32) w 0) i=0) : w.g=0 := by
  let Y := (X:K[X])^32
  let T := sectionT Y w
  let V := vOf Y T
  let P := pOf Y T
  let L := lOf Y T
  have hy : Centered Y 32 := by
    unfold Y
    rw [←Small.target (Small.word w)]
    exact Calc.centered _ (by decide) Small.topY
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hv : Centered V 8 := v_top hy ok.cent
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have v6 : V.coeff 6=0 := by
    have r := (actual_second_H_constant hy w).1
    change V.coeff 6=Y.coeff 30-2*w.a at r
    rw [r,ha,mul_zero,sub_zero]
    exact (coeff_X_pow 32 30).trans (ite_eq_right (by decide))
  have v5 : V.coeff 5=0 := by
    have r := (actual_second_H_constant hy w).2.1
    change V.coeff 5=Y.coeff 29-2*w.b at r
    rw [r,hb,mul_zero,sub_zero]
    exact (coeff_X_pow 32 29).trans (ite_eq_right (by decide))
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have v9 : V.coeff 9=0 := coeff_eq_zero_above hv.degree.le (by decide)
  have v10 : V.coeff 10=0 := coeff_eq_zero_above hv.degree.le (by decide)
  have l10 : L.coeff 10=0 := coeff_eq_zero_above hL (by decide)
  have p10 : P.coeff 10=0 := ok.P10
  have l6 : L.coeff 6=w.f := ok.L6
  have l7 : L.coeff 7=0 := ok.L7
  obtain ⟨_,_,_,_,p7,p6⟩ := Small.leaders w ha hb hx hu
  have eq (i : ℕ) (h : i=10 ∨ i=7 ∨ i=6) :
      2*(w.s*V.coeff (i-2)+w.r*V.coeff (i-1))-P.coeff i-2*w.t*L.coeff i-
        (2*w.s*V.coeff 6-P.coeff 8)*V.coeff i=0 := by
    have a := e i h
    rw [trial,prefix_zero _ _ hx] at a
    exact a
  have q10 := eq 10 (by decide)
  change 2*(w.s*V.coeff 8+w.r*V.coeff 9)-P.coeff 10-2*w.t*L.coeff 10-
      (2*w.s*V.coeff 6-P.coeff 8)*V.coeff 10=0 at q10
  rw [hv.top,v9,v10,l10,p10] at q10
  have hs : w.s=0 := by linear_combination q10/2
  have q7 := eq 7 (by decide)
  change 2*(w.s*V.coeff 5+w.r*V.coeff 6)-P.coeff 7-2*w.t*L.coeff 7-
      (2*w.s*V.coeff 6-P.coeff 8)*V.coeff 7=0 at q7
  rw [v5,v6,l7,v7] at q7
  have hp : P.coeff 7=0 := by linear_combination -q7
  have e7 : P.coeff 7=algebraMap ℚ K (2/3)*w.f*w.g := p7
  rw [e7] at hp
  by_contra hg
  have nf : algebraMap ℚ K (2/3)≠0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (by norm_num)
  have hf : w.f=0 := (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hg)).resolve_left nf
  have q6 := eq 6 (by decide)
  change 2*(w.s*V.coeff 4+w.r*V.coeff 5)-P.coeff 6-2*w.t*L.coeff 6-
      (2*w.s*V.coeff 6-P.coeff 8)*V.coeff 6=0 at q6
  rw [v5,v6,l6,hf,hs] at q6
  have hp6 : P.coeff 6=0 := by linear_combination -q6
  have e6 : P.coeff 6=2*w.d^2*w.f+algebraMap ℚ K (1/3)*w.g^2 := p6
  rw [e6,hf,mul_zero,zero_add] at hp6
  have nz : algebraMap ℚ K (1/3)≠0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (by norm_num)
  exact mul_ne_zero nz (pow_ne_zero 2 hg) hp6

theorem Model.fifth_no_constant [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a<1)
    (hb : A.valuation w.b<1) (hg : A.valuation w.g=1) (ht : A.valuation w.t≤1) :
    A.valuation w.c≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨s,r⟩ := h.low_integral hc ht (.inr (.inr hg))
  by_contra! pole
  let w' := shadow A w w.t 0 w.s w.r
  have a : w'.a=0 := (red_vanish h.a).mpr ha
  have b : w'.b=0 := (red_vanish h.b).mpr hb
  have g : red A w.g=0 := small_slope_forces w' a b rfl rfl
    (fun i e => h.slope_specialization hc ha hb ht s r pole i (by omega))
  exact ((red_vanish h.g).mp g).ne hg

#print axioms small_slope_forces
#print axioms Model.fifth_no_constant
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
