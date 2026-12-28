import FirstPeakOcticMidFrame

/-! After the measurable change of gauge, every letter of each of the eleven original equations has the declared weight. In particular the high coordinates are now both bounded. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {F : Frame A.ValueGroup} {y : K[X]} {w : RowInput K} {d : Gauge K}
    {ρ l δ : K}

omit [CharZero K] in
theorem LastCost.fits (b : LastCost A.valuation d F ρ l δ) (k : d.Valid (raw y w))
    (t : Force.Powers A y ρ)
    (s : A.valuation (y.coeff 29)=A.valuation ρ^3*A.valuation l)
    (h : Integral A (bend (point d (raw y w)) d.m δ)) :
    Criterion.Fits F A.valuation (raw y w) refined := by
  let v := A.valuation
  let x := raw y w
  have ua : 0<v d.a := v.pos_iff.mpr k.ha
  have ub : 0<v d.b := v.pos_iff.mpr k.hb
  have um : 0<v d.m := v.pos_iff.mpr k.hm
  have uq : 0<v (d.q*d.m^2) := v.pos_iff.mpr (mul_ne_zero k.hq (pow_ne_zero _ k.hm))
  have uδ : 0<v δ := b.w.symm ▸ F.hw
  have rate {u : K} (e : v (u/δ)≤1) : v u≤v δ :=
    by rwa [map_div₀,div_le_one₀ uδ] at e
  refine ⟨by simp [refined],?_⟩
  intro i
  change v (x i)≤F.cost (refinedLetters i)
  by_cases n : 43 ≤ i
  · obtain ⟨k0,e⟩ := Nat.exists_eq_add_of_le n
    rw [e,Nat.add_comm]
    have y0 : x (k0+43)=0 := by
      change (if k0+43≤41 then y.coeff (k0+43-21) else 0)=0
      exact ite_eq_right (by omega)
    rw [y0,map_zero];exact zero_le
  by_cases p : 11 ≤ i ∧ i≤41
  · have z : v (x i)=labelCost (v ρ) (v l) i := read_cost t s _ p.1 p.2
    rw [z,b.r,b.label,last_labels F i p.1 p.2]
  by_cases u : i=42
  · subst i
    have e := residual_bound (v:=v) (x:=x 42) um (v.pos_iff.mpr (mul_ne_zero k.ha k.hb))
      (rate h.iv)
    rw [map_mul,b.a,b.b,b.m,b.w] at e
    apply e.trans_eq
    norm_num [refinedLetters,Frame.cost]
    field_simp [F.hp.ne',F.hw.ne',F.hq.ne',F.hr.ne']
  have e : i≤10 := by omega
  interval_cases i
  · change v 0≤_
    rw [map_zero];exact zero_le
  · have g : v (x 1/d.a)≤v δ := rate h.ia
    rw [map_div₀,div_le_iff₀ ua,b.a,b.w] at g
    apply g.trans_eq
    norm_num [refinedLetters,Frame.cost,sq];ac_rfl
  · have g : v (x 2/d.b)≤v δ := rate h.ib
    rw [map_div₀,div_le_iff₀ ub,b.b,b.w] at g
    apply g.trans_eq
    norm_num [refinedLetters,Frame.cost,sq];ac_rfl
  · have g := residual_bound (v:=v) (x:=x 3) um ua (rate h.iF)
    rw [b.a,b.m,b.w] at g
    apply g.trans_eq
    norm_num [refinedLetters,Frame.cost]
    field_simp [F.hp.ne',F.hw.ne']
  · have g := residual_bound (v:=v) (x:=x 4) um ub h.ig
    rw [one_mul,b.b,b.m] at g
    apply g.trans_eq
    norm_num [refinedLetters,Frame.cost,zpow_neg]
    field_simp [F.hp.ne',F.hw.ne']
  · have g : v (d.m*x 5)≤v δ := rate h.ix
    rw [map_mul,mul_comm,←le_div_iff₀ um,b.w,b.m] at g
    apply g.trans_eq
    norm_num [refinedLetters,Frame.cost,zpow_neg]
    field_simp [F.hp.ne',F.hw.ne']
  · have h6 : x 6=1/(d.p*d.q*d.m^2) := k.t
    apply le_of_eq
    rw [h6]
    norm_num [refinedLetters,Frame.cost,b.p,b.q,b.m,map_div₀,map_mul,map_pow,zpow_neg]
    field_simp [F.hw.ne',F.hp.ne']
    rw [b.p,div_one,b.m,mul_pow,mul_comm]
  · have g : v (d.m^2*x 7)≤v δ := rate h.iu
    rw [map_mul,map_pow,mul_comm,←le_div_iff₀ (pow_pos um _),b.w,b.m] at g
    apply g.trans_eq
    norm_num [refinedLetters,Frame.cost,zpow_neg]
    field_simp [F.hp.ne',F.hw.ne']
  · have h8 : x 8=1/(d.p^2*d.q*d.m^3) := k.c
    apply le_of_eq
    rw [h8]
    norm_num [refinedLetters,Frame.cost,b.p,b.q,b.m,map_div₀,map_mul,map_pow,zpow_neg]
    field_simp [F.hw.ne',F.hp.ne']
    rw [b.p,one_pow,div_one,b.m,mul_pow,mul_comm]
  · have g := residual_bound (v:=v) (x:=x 9) uq ua (rate h.iS)
    rw [map_mul,map_pow,b.a,b.m,b.q,map_one,b.w] at g
    apply g.trans_eq
    norm_num [refinedLetters,Frame.cost,zpow_neg]
    field_simp [F.hp.ne',F.hw.ne']
  have g := residual_bound (v:=v) (x:=x 10) uq ub h.ir
  rw [one_mul,map_mul,map_pow,b.b,b.m,b.q,map_one] at g
  apply g.trans_eq
  norm_num [refinedLetters,Frame.cost,zpow_neg]
  field_simp [F.hp.ne',F.hw.ne']

#print axioms LastCost.fits
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
