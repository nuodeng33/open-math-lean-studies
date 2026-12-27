import FirstPeakOcticMidRead

/-! At a primary gauge the normalizations of the two shifted triples give precisely the required six letter bounds. The estimates omit x and the quotient constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge Residual.Paired
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : K[X]} {w : RowInput K} {ρ l : K} {d : Gauge K}

def clip (w : Point K) := {w with x:=0,u:=0}

structure FirstCost {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (d : Gauge K) (F : Frame Γ) (ρ l : K) : Prop where
  m : v d.m=F.m
  a : v d.a=F.a
  b : v d.b=F.b
  p : v d.p=F.p
  q : v d.q=F.q
  r : v ρ=F.r
  w : v l=F.w
  law : Cone F

namespace FirstCost
variable {F : Frame A.ValueGroup}

omit [CharZero K] in
theorem fit (b : FirstCost A.valuation d F ρ l) (k : d.Valid (raw y w))
    (t : Force.Powers A y ρ)
    (s : A.valuation (y.coeff 29)=A.valuation ρ^3*A.valuation l)
    (h : Jet.Integral A (clip (point d (raw y w)))) :
    FitExcept F A.valuation (raw y w) primary := by
  let v := A.valuation
  let x := raw y w
  have ua : 0<v d.a := v.pos_iff.mpr k.ha
  have ub : 0<v d.b := v.pos_iff.mpr k.hb
  have um : 0<v d.m := v.pos_iff.mpr k.hm
  have uq : 0<v (d.q*d.m^2) := v.pos_iff.mpr (mul_ne_zero k.hq (pow_ne_zero _ k.hm))
  refine ⟨b.law.permits,?_⟩
  intro i i5 i7
  change v (x i)≤F.cost (primaryLetters i)
  by_cases n : 43 ≤ i
  · obtain ⟨k0,e⟩ := Nat.exists_eq_add_of_le n
    rw [e,Nat.add_comm]
    have y0 : x (k0+43)=0 := by
      change (if k0+43≤41 then y.coeff (k0+43-21) else 0)=0
      exact ite_eq_right (by omega)
    rw [y0,map_zero];exact zero_le
  by_cases p : 11 ≤ i ∧ i≤41
  · have z : v (x i)=labelCost (v ρ) (v l) i := read_cost t s _ p.1 p.2
    rw [z,b.r,b.w,first_labels F i p.1 p.2]
  by_cases u : i=42
  · subst i
    have e := residual_bound (v:=v) (x:=x 42) um (v.pos_iff.mpr (mul_ne_zero k.ha k.hb)) h.iv
    rw [one_mul,map_mul,b.a,b.b,b.m] at e
    apply e.trans_eq
    norm_num [primaryLetters,Frame.cost,div_eq_mul_inv]
    ac_rfl
  have e : i≤10 := by omega
  interval_cases i
  · change v 0≤_;rw [map_zero];exact zero_le
  · have g : v (x 1/d.a)≤1 := h.ia
    rw [map_div₀,div_le_one₀ ua,b.a] at g
    simpa only [primaryLetters,Frame.cost,zpow_one,zpow_zero,one_mul,mul_one] using g
  · have g : v (x 2/d.b)≤1 := h.ib
    rw [map_div₀,div_le_one₀ ub,b.b] at g
    simpa only [primaryLetters,Frame.cost,zpow_one,zpow_zero,one_mul,mul_one] using g
  · have g := residual_bound (v:=v) (x:=x 3) um ua h.iF
    rw [one_mul,b.a,b.m] at g
    apply g.trans_eq
    norm_num [primaryLetters,Frame.cost,div_eq_mul_inv];ac_rfl
  · have g := residual_bound (v:=v) (x:=x 4) um ub h.ig
    rw [one_mul,b.b,b.m] at g
    apply g.trans_eq
    norm_num [primaryLetters,Frame.cost,div_eq_mul_inv];ac_rfl
  · contradiction
  · have h6 : x 6=1/(d.p*d.q*d.m^2) := k.t
    apply le_of_eq
    rw [h6]
    norm_num [v,primaryLetters,Frame.cost,b.p,b.q,b.m,map_div₀,map_mul,map_pow,
      div_eq_mul_inv,mul_inv,zpow_neg]
    ac_rfl
  · contradiction
  · have h8 : x 8=1/(d.p^2*d.q*d.m^3) := k.c
    apply le_of_eq
    rw [h8]
    norm_num [v,primaryLetters,Frame.cost,b.p,b.q,b.m,map_div₀,map_mul,map_pow,
      div_eq_mul_inv,mul_inv,zpow_neg]
    ac_rfl
  · have g := residual_bound (v:=v) (x:=x 9) uq ua h.iS
    rw [one_mul,map_mul,map_pow,b.a,b.m,b.q] at g
    apply g.trans_eq
    norm_num [primaryLetters,Frame.cost,div_eq_mul_inv,mul_inv,zpow_neg];ac_rfl
  have g := residual_bound (v:=v) (x:=x 10) uq ub h.ir
  rw [one_mul,map_mul,map_pow,b.b,b.m,b.q] at g
  apply g.trans_eq
  norm_num [primaryLetters,Frame.cost,div_eq_mul_inv,mul_inv,zpow_neg];ac_rfl

#print axioms fit
end FirstCost
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! All primary projections, including those on the boundary of an enlarged pair of scales, follow from the original ordered equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge Residual.Paired Semilinear StagesB MF25.BGenericSquare
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {F : Frame Γ} {d : Gauge K} {ρ l : K}

theorem FirstCost.mass_bound (b : FirstCost v d F ρ l) (i : Fin 14)
    (h : Primary.lowOrder i ∨ Primary.highOrder i) :
    v (mass d i.val)≤F.cost (primaryScale i.val) := by
  apply le_of_eq
  fin_cases i <;> norm_num [Primary.lowOrder,Primary.highOrder] at h
  all_goals norm_num [mass,Frame.cost,primaryScale,div_eq_mul_inv,map_mul,map_inv₀,map_pow,
    zpow_neg,b.m,b.a,b.b,b.p,b.q,mul_pow,mul_inv,pow_succ]
  all_goals ac_rfl

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {y : K[X]} {w : RowInput K}

theorem apply_primary {F : Frame A.ValueGroup}
    (hc : CenteredAtZero A.valuation) (m : Model A.valuation y w) (hd : w.d=1)
    (b : FirstCost A.valuation d F ρ l) (k : d.Valid (raw y w))
    (t : Force.Powers A y ρ)
    (s : A.valuation (y.coeff 29)=A.valuation ρ^3*A.valuation l)
    (h : Jet.Integral A (clip (point d (raw y w)))) :
    Primary.Applied A.valuation (raw y w) d :=
  Primary.apply_orders (original_data m hc hd) k (b.fit k t s h) b.m.symm b.mass_bound

#print axioms FirstCost.mass_bound
#print axioms apply_primary
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
