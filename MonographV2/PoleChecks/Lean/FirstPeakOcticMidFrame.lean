import FirstPeakOcticMidAdjust

/-! Choose a largest member of the seven vanishing coordinates together with the ratio and the square root of the second column size. No new field extension is used. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {z : Point K} {m δ : K} {d : Γ}

def height (v : Valuation K Γ) (z : Point K) (m : K) (d : Γ) :=
  max (v z.a) (max (v z.b) (max (v z.f) (max (v z.s) (max (v z.x) (max (v z.u)
    (max (v z.v) (max (v m) d)))))))

structure Measure (v : Valuation K Γ) (z : Point K) (m δ : K) (d : Γ) : Prop where
  square : v z.P=d^2
  positive : 0<d
  chosen : height v z m d=v δ
  small : v δ<1

namespace Measure
variable (h : Measure v z m δ d)
include h
theorem bounds : v z.a≤v δ ∧ v z.b≤v δ ∧ v z.f≤v δ ∧ v z.s≤v δ ∧ v z.x≤v δ ∧
    v z.u≤v δ ∧ v z.v≤v δ ∧ v m≤v δ ∧ d≤v δ := by
  simpa only [height,max_le_iff] using h.chosen.le

theorem pos : 0<v δ := h.positive.trans_le h.bounds.2.2.2.2.2.2.2.2

theorem covers : v z.a=v δ ∨ v z.b=v δ ∨ v z.f=v δ ∨ v z.s=v δ ∨ v z.x=v δ ∨
    v z.u=v δ ∨ v z.v=v δ ∨ v m=v δ ∨ d=v δ := by
  by_contra! bad
  obtain ⟨a,b,f,s,x,u,e,p,q⟩ := h.bounds
  obtain ⟨a',b',f',s',x',u',e',p',q'⟩ := bad
  exact h.chosen.ge.not_gt (max_lt (lt_of_le_of_ne a a') (max_lt (lt_of_le_of_ne b b')
    (max_lt (lt_of_le_of_ne f f') (max_lt (lt_of_le_of_ne s s') (max_lt (lt_of_le_of_ne x x')
      (max_lt (lt_of_le_of_ne u u') (max_lt (lt_of_le_of_ne e e')
        (max_lt (lt_of_le_of_ne p p') (lt_of_le_of_ne q q')))))))))

#print axioms bounds
#print axioms pos
#print axioms covers
end Measure

variable {A : ValuationSubring K} {k : Reserve A.ValueGroup} {s : PairScale K}
    {a b : K} {x : ℕ → K}

theorem exists_measure (u : Setup A.valuation x s k) (l : Aligned A.valuation x s a b k)
    (i : Integral A (point (s.gauge a b) x)) (c : Center (reduce A (point (s.gauge a b) x))) :
    ∃ δ, Measure A.valuation (point (s.gauge a b) x) s.m δ (k.b/k.r^3) := by
  let z := point (s.gauge a b) x
  let d := k.b/k.r^3
  have t : d<1 := (div_lt_one₀ (pow_pos k.r0 _)).mpr l.strict
  have p : 0<d := div_pos k.b0 (pow_pos k.r0 _)
  have h : height A.valuation z s.m d<1 := by
    simp only [height,max_lt_iff]
    exact ⟨(red_vanish i.ia).mp c.a,(red_vanish i.ib).mp c.b,
      (red_vanish i.iF).mp c.f,(red_vanish i.iS).mp c.s,(red_vanish i.ix).mp c.x,
      (red_vanish i.iu).mp c.u,(red_vanish i.iv).mp c.e,u.m.trans_lt k.m1,t⟩
  obtain ⟨δ,r⟩ := A.valuation_surjective (height A.valuation z s.m d)
  refine ⟨δ,?_,p,r.symm,r.trans_lt h⟩
  apply (u.sizes (a:=a) (b:=b)).2.1.trans
  rw [l.av,l.bv,l.base,div_pow,←pow_mul,mul_div_mul_left _ _ k.m0.ne']

#print axioms exists_measure

def Visible (y : Point K) := y.a≠0 ∨ y.b≠0 ∨ y.f≠0 ∨ y.s≠0 ∨ y.x≠0 ∨ y.u≠0 ∨
  y.v≠0 ∨ y.L≠0 ∨ y.P≠0

variable {g : A.ValueGroup}

theorem Measure.integral (h : Measure A.valuation z m δ g) (i : Integral A z) :
    Integral A (bend z m δ) := by
  have e {u : K} (b : A.valuation u≤A.valuation δ) : A.valuation (u/δ)≤1 :=
    by rw [map_div₀,div_le_one₀ h.pos];exact b
  obtain ⟨a,b,f,s,x,u,t,j,q⟩ := h.bounds
  refine ⟨e x,i.it,i.ic,e t,e u,e a,e f,e s,e b,i.ig,i.ir,i.iN,?_,i.iQ,e j,?_⟩
  · change A.valuation (z.P/δ^2)≤1
    rw [map_div₀,map_pow,div_le_one₀ (pow_pos h.pos _),h.square]
    exact pow_le_pow_left₀ zero_le q _
  change A.valuation 0≤1
  rw [map_zero];exact zero_le

theorem Measure.visible (h : Measure A.valuation z m δ g) :
    Visible (reduce A (bend z m δ)) := by
  have e {u : K} (b : A.valuation u=A.valuation δ) : red A (u/δ)≠0 := by
    have l : A.valuation (u/δ)=1 := by rw [map_div₀,b,div_self h.pos.ne']
    exact fun s => l.ge.not_gt ((red_vanish l.le).mp s)
  have p (q : g=A.valuation δ) : red A (z.P/δ^2)≠0 := by
    have l : A.valuation (z.P/δ^2)=1 := by
      rw [map_div₀,map_pow,h.square,q,div_self (pow_ne_zero _ h.pos.ne')]
    exact fun s => l.ge.not_gt ((red_vanish l.le).mp s)
  exact h.covers.imp e (Or.imp e (Or.imp e (Or.imp e (Or.imp e (Or.imp e
    (Or.imp e (Or.imp e p)))))))

#print axioms Measure.integral
#print axioms Measure.visible
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Determine the two remaining weights from the original physical parameter and the direction sizes. The three unused slots are filled by the original radius. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {z : Point K} {ρ l δ : K} {d : Gauge K} {F : Frame Γ}
    {k : Reserve Γ} {a b : K} {x : ℕ → K} {s : PairScale K}

structure LastCost (v : Valuation K Γ) (d : Gauge K) (F : Frame Γ) (ρ l δ : K) : Prop where
  r : v ρ=F.r
  w : v δ=F.w
  m : v d.m=F.p*F.w
  a : v d.a=F.r^6*F.p*F.w
  b : v d.b=F.r^3*F.q*F.w
  p : v d.p=1
  q : d.q=1
  label : v l=F.r^4*F.w^2*F.p*F.q

theorem last_frame (h : Setup v x s k) (p : Aligned v x s a b k) (r : v ρ=k.r)
    (u : v l=k.w) (m : Measure v z s.m δ (k.b/k.r^3)) :
    ∃ F, LastCost v (s.gauge a b) F ρ l δ := by
  let P := k.m/v δ
  let Q := (k.b/k.r^3)/v δ
  have a0 : 0<P := div_pos k.m0 m.pos
  have b0 : 0<Q := div_pos m.positive m.pos
  have a1 : P≤1 := (div_le_one₀ m.pos).mpr (h.m.symm.trans_le m.bounds.2.2.2.2.2.2.2.1)
  have b1 : Q≤1 := (div_le_one₀ m.pos).mpr m.bounds.2.2.2.2.2.2.2.2
  have eq : P*v δ=k.m := div_mul_cancel₀ _ m.pos.ne'
  have j : Q*v δ=k.b/k.r^3 := div_mul_cancel₀ _ m.pos.ne'
  have i : k.r^3*Q*v δ=k.b := by
    rw [mul_assoc,j,mul_div_cancel₀ _ (pow_ne_zero _ k.r0.ne')]
  let f : Frame Γ := ⟨k.r,v δ,k.r,k.r,k.r,P,Q,k.r0,m.pos,k.r0,k.r0,k.r0,a0,b0,
    k.r1,m.small,k.r1,k.r1,k.r1,a1,b1⟩
  refine ⟨f,r,rfl,h.m.trans eq.symm,?_,p.bv.trans i.symm,p.unit,p.q,?_⟩
  · change v a=k.r^6*P*v δ
    rw [p.av,p.base,mul_assoc,eq,mul_comm]
  change v l=k.r^4*v δ^2*P*Q
  rw [u]
  apply mul_left_cancel₀ (pow_ne_zero 5 k.r0.ne')
  rw [←p.mass,p.base,←eq,←i,show k.r^6=k.r^5*k.r from pow_succ _ 5,
    show k.r^4=k.r^3*k.r from pow_succ _ 3,sq]
  ac_rfl

theorem LastCost.weights (b : LastCost v d F ρ l δ) (i : Fin 14) (h : Refined.selected i) :
    v (refineMass d δ i.val)≤F.cost (refinedScale i.val) := by
  apply le_of_eq
  fin_cases i <;> norm_num [Refined.selected] at h
  all_goals
    norm_num [refineMass,mass,Frame.cost,refinedScale,map_div₀,map_mul,map_pow,zpow_neg,
      b.m,b.w,b.a,b.b,b.p,b.q]
    field_simp [F.hr.ne',F.hw.ne',F.hp.ne',F.hq.ne']

#print axioms last_frame
#print axioms LastCost.weights
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
