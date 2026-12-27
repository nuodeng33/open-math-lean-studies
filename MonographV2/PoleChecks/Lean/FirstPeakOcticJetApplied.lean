import FirstPeakOcticJetActual

/-! The scalar bounds are obtained before reducing the true physical solution. All normalized labels and the two independent low coefficients belong to the valuation ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Rates
variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b d o : K}

structure Basis (A : ValuationSubring K) (y : K[X]) (w : RowInput K) (ρ a b : K) : Prop where
  powers : Force.Powers A y ρ
  sizes : Frame (A.valuation a) (A.valuation b) (A.valuation ρ^2) (A.valuation (y.coeff 29))
  ea : A.valuation (Force.evenHead y w)≤A.valuation a
  eb : A.valuation (Force.oddHead y w)≤A.valuation b
  ef : A.valuation w.f≤A.valuation a
  eg : A.valuation w.g≤A.valuation b
  es : A.valuation w.s≤A.valuation a
  er : A.valuation w.r≤A.valuation b

structure Free (A : ValuationSubring K) (w : RowInput K) : Prop where
  x : A.valuation w.x≤1
  t : A.valuation w.t≤1
  u : A.valuation w.u≤1
  c : A.valuation w.c≤1

structure Scales (A : ValuationSubring K) (y : K[X]) (ρ a b d o : K) : Prop where
  top : A.valuation d=front (A.valuation a) (A.valuation b) (A.valuation ρ^2) (A.valuation (y.coeff 29))
  oddTop : A.valuation o=odd (A.valuation b) (A.valuation (y.coeff 29))

omit [CharZero K] in
theorem choose_amplitudes (A : ValuationSubring K) (y : K[X]) (ρ a b : K) :
    ∃ d o, Scales A y ρ a b d o := by
  let v := A.valuation
  have choose (i j : K) : ∃ k, v k=max (v i) (v j) := by
    rcases le_total (v i) (v j) with e|e
    · exact ⟨j,(max_eq_right e).symm⟩
    exact ⟨i,(max_eq_left e).symm⟩
  obtain ⟨o,c⟩ := choose b (y.coeff 29)
  obtain ⟨k,h⟩ := choose (ρ^2) o
  obtain ⟨d,r⟩ := choose a k
  rw [h,map_pow,c] at r
  exact ⟨d,o,r,c⟩

namespace Basis
variable (z : Basis A y w ρ a b) (free : Free A w) (s : Scales A y ρ a b d o)

omit [CharZero K] in
include z s in
theorem positive : d≠0 ∧ o≠0 := by
  apply And.intro
  · apply A.valuation.pos_iff.mp
    rw [s.top]
    exact z.sizes.up.trans_le (le_max_left _ _)
  apply A.valuation.pos_iff.mp
  rw [s.oddTop]
  exact z.sizes.vp.trans_le (le_max_left _ _)

omit [CharZero K] in
include z free in
theorem raw (i : ℕ) :
    A.valuation (bare y w i)≤Weight.value (A.valuation a) (A.valuation b)
      (A.valuation ρ^2) (A.valuation (y.coeff 29)) (tag i) := by
  have l := z.powers.labels
  by_cases e : i≤18
  · interval_cases i
    · simp [bare,tag,Weight.value]
    · simpa [bare,tag,Weight.value] using z.ea
    · simpa [bare,tag,Weight.value] using z.eb
    · simpa [bare,tag,Weight.value] using z.ef
    · simpa [bare,tag,Weight.value] using z.eg
    · simpa [bare,tag,Weight.value] using free.x
    · simpa [bare,tag,Weight.value] using free.t
    · simpa [bare,tag,Weight.value] using free.u
    · simpa [bare,tag,Weight.value] using free.c
    · simpa [bare,tag,Weight.value] using z.es
    · simpa [bare,tag,Weight.value] using z.er
    · simpa [bare,tag,Weight.value] using (l 30).le
    · simp [bare,tag,Weight.value]
    · simpa [bare,tag,Weight.value] using z.powers.lower.le.trans z.sizes.signal
    · simpa [bare,tag,Weight.value,←pow_mul] using (l 28).le
    · simpa [bare,tag,Weight.value,←pow_mul,mul_comm] using (l 25).le
    · simpa [bare,tag,Weight.value,←pow_mul] using (l 26).le
    · simpa [bare,tag,Weight.value,←pow_mul,mul_comm] using (l 23).le
    simpa [bare,tag,Weight.value,←pow_mul] using (l 24).le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 19≤ i by omega)
  have q : bare y w (19+j)=0 := by rw [add_comm];rfl
  rw [q,map_zero]
  exact zero_le

omit [CharZero K] in
include z free s in
theorem integral (i : ℕ) : A.valuation (packed y w d o i)≤1 := by
  let v := A.valuation
  obtain ⟨dn,on'⟩ := z.positive s
  have ad : v a≤v d := (le_max_left _ _).trans s.top.ge
  have yo : v (y.coeff 29)≤v o := (le_max_right _ _).trans s.oddTop.ge
  have bo : v b≤v o := (le_max_left _ _).trans s.oddTop.ge
  have yd : v ρ^2≤v d := (le_max_left _ _).trans ((le_max_right _ _).trans s.top.ge)
  have od : v o≤v d := s.oddTop.le.trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans s.top.ge))
  have div {j k : K} (nz : k≠0) (h : v j≤v k) : v (j/k)≤1 := by
    rw [map_div₀,div_le_one₀ (v.pos_iff.mpr nz)]
    exact h
  have slot (j : Fin 31) :
      v (y.coeff j.val/Force.denominator d o j.val)≤1 :=
    div (by unfold Force.denominator;split <;> simp [dn,on'])
      (Force.label_at z.powers yd yo j)
  match i with
  | 0 => exact s.top.le.trans z.sizes.small.le
  | 1 => exact div dn (z.ea.trans ad)
  | 2 => exact div on' (z.eb.trans bo)
  | 3 => exact div dn (z.ef.trans ad)
  | 4 => exact div on' (z.eg.trans bo)
  | 5 => exact free.x
  | 6 => exact free.t
  | 7 => exact free.u
  | 8 => exact free.c
  | 9 => exact div dn (z.es.trans ad)
  | 10 => exact div on' (z.er.trans bo)
  | 11 => exact div dn ((z.powers.labels 30).le.trans yd)
  | 12 => exact div on' yo
  | 13 =>
    apply div (mul_ne_zero on' dn)
    rw [z.powers.lower,map_mul]
    exact mul_le_mul yo yd zero_le zero_le
  | 14 =>
    apply div (pow_ne_zero _ dn)
    rw [map_pow]
    exact (z.powers.labels 28).le.trans ((pow_mul (v ρ) 2 2).le.trans
      (pow_le_pow_left₀ zero_le yd 2))
  | 15 =>
    apply div (mul_ne_zero on' (pow_ne_zero _ dn))
    rw [map_mul,map_pow]
    exact (z.powers.labels 25).le.trans
      (mul_le_mul yo ((pow_mul (v ρ) 2 2).le.trans (pow_le_pow_left₀ zero_le yd 2)) zero_le zero_le)
  | 16 =>
    apply div (pow_ne_zero _ dn)
    rw [map_pow]
    exact (z.powers.labels 26).le.trans ((pow_mul (v ρ) 2 3).le.trans
      (pow_le_pow_left₀ zero_le yd 3))
  | 17 =>
    apply div (mul_ne_zero on' (pow_ne_zero _ dn))
    rw [map_mul,map_pow]
    exact (z.powers.labels 23).le.trans
      (mul_le_mul yo ((pow_mul (v ρ) 2 3).le.trans (pow_le_pow_left₀ zero_le yd 3)) zero_le zero_le)
  | 18 =>
    apply div (pow_ne_zero _ dn)
    rw [map_pow]
    exact (z.powers.labels 24).le.trans ((pow_mul (v ρ) 2 4).le.trans
      (pow_le_pow_left₀ zero_le yd 4))
  | 19 => exact div dn od
  | i+20 =>
    rw [packed]
    by_cases p : i<23
    · rw [ite_eq_left p];exact slot ⟨i,by omega⟩
    rw [ite_eq_right p,map_zero]
    exact zero_le

#print axioms choose_amplitudes
#print axioms positive
#print axioms raw
#print axioms integral
end Basis
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The normalized polynomial system is small at every genuine solution in the integral chart with the indicated companion bounds. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare Residual
open FiniteLayer (expr_map)
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b d o : K}
    (hc : CenteredAtZero A.valuation) (z : Basis A y w ρ a b) (free : Free A w)
include hc z free

theorem estimates (s : Scales A y ρ a b d o) :
    Expansion A.valuation (packed y w d o) (A.valuation a) (A.valuation b) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let x (i : ℕ) := liftTo A _ (z.integral free s i)
  let φ := rat A.subtype
  have inj : Function.Injective φ := A.subtype_injective
  have bd (r : A) : A.valuation (φ r)≤1 := (A.valuation_le_one_iff _).mpr r.property
  have same : φ ∘ x=packed y w d o := rfl
  obtain ⟨dn,on'⟩ := z.positive s
  have h : Normed φ A.valuation x (A.valuation a) (A.valuation b)
      (A.valuation ρ^2) (A.valuation (y.coeff 29)) := by
    refine ⟨s.top,?_,?_⟩
    · change A.valuation d*A.valuation (o/d)=_
      rw [←map_mul,mul_div_cancel₀ _ dn]
      exact s.oddTop
    intro i
    rw [inputAt,expr_map,same]
    change A.valuation (inputAt _ i)≤_
    rw [unpack _ _ _ _ dn on']
    exact z.raw free i
  exact expansion φ inj A.valuation z.sizes h bd

theorem applied (m : Model A.valuation y w) (hd : w.d=1) :
    Paired.Near A.valuation (Paired.normalized (principal (bare y w)) a b) 1 1 := by
  obtain ⟨d,o,s⟩ := choose_amplitudes A y ρ a b
  obtain ⟨dn,on'⟩ := z.positive s
  rw [←unpack y w d o dn on']
  apply normalized_solution (A.valuation.pos_iff.mp z.sizes.up)
    (A.valuation.pos_iff.mp z.sizes.vp) (estimates hc z free s)
  intro j
  rw [unpack_labels _ _ _ _ dn on' m.center,unpack_data _ _ _ _ dn on' hd,m.solve]
  rfl

#print axioms estimates
#print axioms applied
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
