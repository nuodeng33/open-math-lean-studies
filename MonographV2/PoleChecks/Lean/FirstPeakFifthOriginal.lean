import FirstPeakFifthStrong
import FirstPeakThinOriginal

/-! The opposite cases for the independent quotient exhaust the geometric valuation group. Both contradict the physical labels and the signed scale separation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {ρ u m : K}
namespace Context
variable (h : Context A Y w ρ u m)
include h

theorem phase (e : Ratio A w.f (u^6)=0) (t : Ratio A m (u^3)^2=0) :
    A.valuation (w.x*u^3)≠1 := by
  let v := A.valuation
  have a := (red_vanish h.inputs.vf).mp e
  have b := (red_vanish h.inputs.sm).mp (sq_eq_zero_iff.mp t)
  rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow] at a b
  have r := h.high.resolve_right (not_or.mpr ⟨a.ne,b.ne⟩)
  intro q
  have m : v w.x⁻¹=v u^3 := by
    rw [map_mul,map_pow] at q
    rw [map_inv₀,inv_eq_of_mul_eq_one_right q]
  apply (separate_square h.sep).2
  rw [r,m,←pow_mul]

theorem excluded : False := by
  let _ : CharZero (ResidueField A) := residual_charZero h.hc
  let z := w.t⁻¹
  let q := z^2*w.c
  let d := z*w.r
  let D := Thin.input Y w z
  let O := Calc.observations D z q
  let R := Calc.labelPart (red A ∘ Calc.vector Y w u)
  let v := A.valuation
  have result (i : Fin 15) : reads A (O i/u^Calc.levelOf i)
      (Calc.valueAt (red A ∘ Calc.vector Y w u) i) := h.truncate.result h.hc i
  have zero (i : Fin 15) (e : Calc.levelOf i=0) :
      reads A (O i) (Calc.valueAt (red A ∘ Calc.vector Y w u) i) := by
    have t := result i
    rwa [e,pow_zero,div_one] at t
  have hb : reads A (O 0) (-1/3) := zero 0 rfl
  have h11 : reads A (O 1) (-1/27) := zero 1 rfl
  have N : reads A (D.N/u^6) (-2*Ratio A w.f (u^6)/3) := result 6
  have U : reads A (O 7) (1/3) := zero 7 rfl
  have V : v (O 8/u^6)≤1 := (result 8).1
  have W : v (O 9/u^6)≤1 := (result 9).1
  have b : reads A (O 12/u^6)
      (-(5*Ratio A (3*Y.coeff 29-8*w.b) (u^3)^2/16+R)) := result 12
  have sr := ratio h.inputs h.equations hb
  obtain ⟨init,J⟩ := initial h.inputs h.equations hb h11 (zero 2 rfl).1
    (result 3) (result 4) R (result 5) N h.response.1 h.visible
  have u0 := sr.2
  change Ratio A (w.s/w.r) (u^6)=Ratio A w.f (u^6)-Ratio A d m^2*Ratio A m (u^3)^2+
    (2*Ratio A q m*Ratio A d m)*Ratio A m (u^3)^2/3 at u0
  rw [←u0] at init
  have Q := actual_quotient h.model h.ng z
  obtain ⟨dm,ct⟩ := h.tag init.nonzero
  obtain ⟨sep,top⟩ := h.active dm
  rcases lt_or_ge (v (w.x*m)) 1 with sm | ge
  · have rel : Ratio A q m≠0 → v ((w.s-w.f*w.r)/m)≤1 := by
      intro a
      apply h.shifted
      refine h.qBound.eq_of_not_lt ?_
      intro e
      exact a (reads.of_lt (show v (q/m)<1 by
        rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr h.mn)];exact e)).2
    exact weak_false h.inputs h.equations Q R J N U W b sm rel h.phase top init
  have c := strong h.inputs h.equations Q R J N U V W b (result 10) h.response.2
    (zero 14 rfl).1 (zero 13 rfl).1 (zero 11 rfl) sr.1 ge
  exact init.strong c sep ct top

#print axioms phase
#print axioms excluded
end Context
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The entire fifth unit chart at a fixed residue-trivial place on the original first pencil is empty. Only the normalized geometric coordinate is changed by a seventh root. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail IsLocalRing MF25.ReflectionSixthPacket
noncomputable section
set_option maxHeartbeats 4900000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {ρ : K} {q : FirstPlaces} {σ : FirstEmb K}

theorem Passage.no_fifth (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hq : retainedAway q)
    (h : Passage A.valuation (original K σ) ρ)
    (ha : A.valuation ((highCoeffs (original K σ).val).atScale ρ).a<1)
    (hb : A.valuation ((highCoeffs (original K σ).val).atScale ρ).b<1)
    (hg : A.valuation (ρ^7*(originalRows (original K σ).val).G)=1) : False := by
  let x := original K σ
  have hf : A.valuation (inputAt x ρ).f<1 := (h.model hc).f.lt_of_ne
    (fun e => (h.sixth_smaller hc ha hb e).ne hg)
  let w := inputAt x ρ
  have fn : w.g≠0 := A.valuation.ne_zero_iff.mp (hg.trans_ne one_ne_zero)
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq w.g⁻¹ (by decide : 0<7)
  have un : A.valuation l=1 := by
    have e : A.valuation l^7=1^7 := by
      rw [←map_pow,hl,map_inv₀,show A.valuation w.g=1 from hg,inv_one,one_pow]
    exact (pow_left_inj₀ zero_le zero_le (by decide : (7:ℕ)≠0)).mp e
  have ln := A.valuation.ne_zero_iff.mp (un.trans_ne one_ne_zero)
  let δ := l*ρ
  have dn : δ≠0 := mul_ne_zero ln h.nz
  have ds : A.valuation δ<1 := by rw [show δ=l*ρ from rfl,map_mul,un,one_mul];exact h.small
  have cp (j : Fin 31) : (targetAt x δ).coeff j.val=δ^(32-j.val)*target K dst₁ j := by
    rw [targetAt,Dilation.exact_slot dn 32 j.val (by omega)]
    exact congrArg (δ^(32-j.val)* ·) (congrFun ((AffineB.output_iff x.val _).mp x.property) j)
  have data_eq : inputAt x δ=dilate l w := by
    unfold δ w inputAt dilate
    simp only [mul_pow,mul_assoc]
  have same (k : ℕ) (p : K) : A.valuation (l^k*p)=A.valuation p := by
    rw [map_mul,map_pow,un,one_pow,one_mul]
  have z := h.model hc
  have a : A.valuation (inputAt x δ).a≤1 := by rw [data_eq];exact (same 2 _).trans_le z.a
  have b : A.valuation (inputAt x δ).b≤1 := by rw [data_eq];exact (same 3 _).trans_le z.b
  have d : A.valuation (inputAt x δ).d≤1 := by rw [data_eq];exact (same 4 _).trans_le z.d
  have f : A.valuation (inputAt x δ).f≤1 := by rw [data_eq];exact (same 6 _).trans_le z.f
  have g : A.valuation (inputAt x δ).g≤1 := by rw [data_eq];exact (same 7 _).trans_le z.g
  have m : Model A.valuation (targetAt x δ) (inputAt x δ) := by
    refine ⟨Dilation.centered dn (AffineB.F_top x.val) (by decide),?_,a,b,d,f,g,
      rows_dilate dn (AffineB.F_top x.val) _ (original_rows x.val)⟩
    intro j
    rw [cp,GeometricMass.target_eq]
    exact Six.small_times _ (by rw [map_pow];exact pow_lt_one₀ zero_le ds (by omega)) (hc.bound _)
  have ha' : A.valuation (inputAt x δ).a<1 := by rw [data_eq];exact (same 2 _).trans_lt ha
  have hb' : A.valuation (inputAt x δ).b<1 := by rw [data_eq];exact (same 3 _).trans_lt hb
  have hf' : A.valuation (inputAt x δ).f<1 := by rw [data_eq];exact (same 6 _).trans_lt hf
  have hg' : (inputAt x δ).g=1 := by
    rw [data_eq]
    change l^7*w.g=1
    rw [hl,inv_mul_cancel₀ fn]
  have sep := Fifth.nonresonance hs hq dn
    (show A.valuation (inputAt x δ).g=1 by rw [hg',map_one])
  obtain ⟨u,v,j⟩ := Fifth.start hc m cp ha' hb' hg' hf' dn ds sep
  exact j.excluded

#print axioms Passage.no_fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
