import FirstPeakFifthScale
import FirstPeakFifthRatio
import FirstPeakFifth

/-! The seventh-order truncation holds for the true target. In particular the degree twenty-nine label is bounded before any limit equations are evaluated. -/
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
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {ρ u m : K}

structure Context (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) (ρ u m : K)
    [Algebra PencilField K] extends Bounds A Y w ρ u m where
  hc : CenteredAtZero A.valuation
  model : Model A.valuation Y w
  labels : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*GeometricMass.target K dst₁ i
  ng : w.g=1
  nr : ρ≠0
  sep : Separated A.valuation ρ w
  inv : w.t≠0
  nine : reads A (2*((w.t⁻¹)^2*w.c)*w.r) 1
  shift : w.r≠0

variable [Algebra PencilField K]
theorem start [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (h : Model A.valuation Y w) (labels : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (a0 : A.valuation w.a<1) (b0 : A.valuation w.b<1) (g0 : w.g=1)
    (f0 : A.valuation w.f<1) (r : ρ≠0) (s : A.valuation ρ<1)
    (sep : Separated A.valuation ρ w) : ∃ u m, Context A Y w ρ u m := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  have g : v w.g=1 := by rw [g0,map_one]
  have t := h.fifth hc a0 b0 g
  have n := v.pos_iff.mp (zero_lt_one.trans t)
  have nr := (Wide.direction h hc a0 b0 g t).2.1
  obtain ⟨q,x,d⟩ := Wide.fifth h hc t a0 b0 g
  have p := h.prefix_small hc a0 b0
  have high := (h.read_auxiliary hc).2.2
  let y := shadow A w 0 0 0 0
  have hz := (Head.main y (red A (entry Y w))).1
  rw [show y.a=0 from (reads.of_lt a0).2,mul_zero,zero_mul] at hz
  have hs := (red_vanish high.1).mp (high.2.trans hz)
  have edge {i : Fin 31} {j : K} (hj : v j<1) :
      v (3*Y.coeff i.val-8*j)<1 :=
    by
      apply v.map_sub_lt
      · rw [map_mul, show v 3=1 by simpa only [Nat.cast_ofNat] using hc.integer_unit 3 (by decide), one_mul]
        exact h.small i
      rw [map_mul, show v 8=1 by simpa only [Nat.cast_ofNat] using hc.integer_unit 8 (by decide), one_mul]
      exact hj
  have small (i : Fin 9) : v (upper ρ Y w i)<1 := by
    fin_cases i
    · exact d
    · exact q
    · exact x
    · exact edge (i:=29) b0
    · exact edge (i:=30) a0
    · exact p
    · exact hs
    · exact s
    exact f0
  have nine := (Wide.pairs h hc a0 b0 g t).2
  rw [g0,red_one,show 2*(w.t⁻¹*w.c)*(w.t⁻¹*w.r)=2*((w.t⁻¹)^2*w.c)*w.r by ring] at nine
  obtain ⟨u,m,eq⟩ := choose A Y w ρ (mul_ne_zero (inv_ne_zero n) nr) small
  exact ⟨u,m,eq,hc,h,labels,g0,r,sep,n,nine,nr⟩

namespace Context
variable (h : Context A Y w ρ u m)
include h

theorem dBound : A.valuation (w.t⁻¹*w.r)≤A.valuation m := by
  have t : A.valuation (w.t⁻¹*w.r)≤A.valuation u^0*A.valuation m^1 := h.major 0
  rwa [pow_zero,pow_one,one_mul] at t

theorem qBound : A.valuation ((w.t⁻¹)^2*w.c)≤A.valuation m := by
  have t : A.valuation ((w.t⁻¹)^2*w.c)≤A.valuation u^0*A.valuation m^1 := h.major 1
  rwa [pow_zero,pow_one,one_mul] at t

theorem lBound : A.valuation (3*Y.coeff 29-8*w.b)≤A.valuation m := by
  have t : A.valuation (3*Y.coeff 29-8*w.b)≤A.valuation u^0*A.valuation m^1 := h.major 3
  rwa [pow_zero,pow_one,one_mul] at t

theorem kBound : A.valuation (3*Y.coeff 30-8*w.a)≤A.valuation u^6*A.valuation m := by
  have t : A.valuation (3*Y.coeff 30-8*w.a)≤A.valuation u^6*A.valuation m^1 := h.major 4
  rwa [pow_one] at t

theorem zBound : A.valuation w.t⁻¹≤A.valuation m^2 := by
  let v := A.valuation
  let z := w.t⁻¹
  let q := z^2*w.c
  have val : v (2*q*w.r)=1 := unit_read h.nine one_ne_zero
  have y : v 2=1 := by simpa only [Nat.cast_ofNat] using h.hc.integer_unit 2 (by decide)
  change v z≤v m^2
  rw [show z=z*(2*q*w.r)/(2*q*w.r) from
      (mul_div_cancel_right₀ _ (v.ne_zero_iff.mp (val.trans_ne one_ne_zero))).symm,
      map_div₀,val,div_one,show z*(2*q*w.r)=2*(q*(z*w.r)) by ring,map_mul,
      y,one_mul,map_mul,sq (v m)]
  exact mul_le_mul h.qBound h.dBound zero_le zero_le

theorem oddBound :
    let v := A.valuation
    v (Y.coeff 29)*v ρ^2≤v u^6*v m^2 ∧ v (Y.coeff 29)≤v u^7 ∧ v (Y.coeff 29)<v m := by
  let v := A.valuation
  let J := 3*Y.coeff 29-8*w.b
  let K0 := 3*Y.coeff 30-8*w.a
  let H := hOf Y (sectionT Y w)
  have large : v H≤v u^6*v m^2 := h.major 6
  obtain ⟨t,r,_⟩ := Thin.UnitPhase.physical_size h.hc h.labels
  have k : Thin.UnitPhase.obstruction Y=24*H-15*(K0*J) := by
    have a := (Thin.High.actual h.model.center w).1
    change 24*H=15*K0*J+8*Y.coeff 27-7*Y.coeff 29*Y.coeff 30 at a
    rw [Thin.UnitPhase.obstruction]
    linear_combination -a
  have m0 : v (Y.coeff 29)*v ρ^2≤v u^6*v m^2 := by
    rw [←t,k]
    apply v.map_sub_le
    · rw [map_mul,show v 24=1 by simpa only [Nat.cast_ofNat] using h.hc.integer_unit 24 (by decide),one_mul]
      exact large
    rw [map_mul,show v 15=1 by simpa only [Nat.cast_ofNat] using h.hc.integer_unit 15 (by decide),one_mul,
      map_mul,sq (v m),←mul_assoc]
    exact mul_le_mul h.kBound h.lBound zero_le zero_le
  have k0 : v (Y.coeff 29)^5≤v u^18*v m^6 := by
    calc
      _ = v (Y.coeff 29)^3*v (Y.coeff 29)^2 := by rw [←pow_add]
      _ ≤ v (Y.coeff 29)^3*(v ρ^3)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le r 2) zero_le
      _ = (v (Y.coeff 29)*v ρ^2)^3 := by rw [mul_pow,←pow_mul,←pow_mul]
      _ ≤ (v u^6*v m^2)^3 := pow_le_pow_left₀ zero_le m0 _
      _ = _ := by rw [mul_pow,←pow_mul,←pow_mul]
  have su : v m<1 := h.small.trans_lt (pow_lt_one₀ zero_le h.su (by decide))
  refine ⟨m0,?_,?_⟩
  · by_contra! e
    have v0 := (pow_lt_pow_left₀ e zero_le (by decide : (5:ℕ)≠0)).trans_le k0
    have q0 := v0.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.small 6) zero_le)
    rw [←pow_mul,←pow_mul,←pow_add] at q0
    exact q0.not_ge (pow_le_pow_of_le_one zero_le h.su.le (by decide))
  by_contra! e
  have k1 := k0.trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h.su.le))
  rw [show v m^6=v m^5*v m from pow_succ _ 5] at k1
  exact (pow_le_pow_left₀ zero_le e 5).not_gt
    (k1.trans_lt (mul_lt_of_lt_one_right (pow_pos (v.pos_iff.mpr h.mn) _) su))

#print axioms start
#print axioms dBound
#print axioms zBound
#print axioms oddBound
end Context
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Recover each retained variable in the physical truncation. The maximal terms among the scaled rows are nonzero on the residue field. -/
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
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    [Algebra PencilField K] {Y : K[X]} {w : RowInput K} {ρ u m : K}

namespace Context
variable (h : Context A Y w ρ u m)
include h

theorem even (j : Fin 31) (e : j.val%2=0) :
    A.valuation (Y.coeff j.val)≤A.valuation u^(32-j.val) := by
  rw [(Thin.UnitPhase.physical_size h.hc h.labels).2.2 j,ite_eq_left e]
  exact pow_le_pow_left₀ zero_le h.target _

theorem truncate : Calc.Window A Y w u := by
  let v := A.valuation
  have odd (j : Fin 31) (e : j.val%2≠0) : v (Y.coeff j.val)≤v u^7 := by
    rw [(Thin.UnitPhase.physical_size h.hc h.labels).2.2 j,ite_eq_right e]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (h.target.trans h.su.le))).trans
      h.oddBound.2.1
  have small (i : Fin 7) (e : b i=6) (f : c i=1) : v (data Y w i)≤v u^7 := by
    have t := h.major i
    rw [e,f,pow_one] at t
    refine (t.trans (mul_le_mul_of_nonneg_left h.small zero_le)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_of_le_one zero_le h.su.le (by decide)
  refine ⟨h.model,h.un,h.su,h.ng,?_,?_,small 5 rfl rfl,small 2 rfl rfl,small 4 rfl rfl⟩
  · have div (y : K) (n : ℕ) (e : v y≤v u^n) : v (y/u^n)≤1 := by
      rw [map_div₀,div_le_one₀ (v.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow];exact e
    intro i
    by_cases e : i<11
    · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨
         i=7 ∨ i=8 ∨ i=9 ∨ i=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h.su.le
      · exact div _ 2 (h.even 30 (by decide))
      · exact (map_zero v).trans_le (show (0:_ )≤1 from zero_le)
      · exact div _ 4 (h.even 28 (by decide))
      · exact div _ 6 (h.even 26 (by decide))
      · exact h.model.d
      · exact div _ 6 h.sixth
      · exact div _ 3 (h.dBound.trans h.small)
      · exact div _ 3 (h.qBound.trans h.small)
      · exact div _ 3 (h.lBound.trans h.small)
      apply div _ 6
      exact h.zBound.trans ((pow_le_pow_left₀ zero_le h.small 2).trans_eq (pow_mul _ 3 2).symm)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 11≤ i by omega)
    rw [Nat.add_comm]
    change v 0≤1
    rw [map_zero];exact zero_le
  intro j d e f
  by_cases l : j.val%2=0
  · exact (h.even j l).trans (pow_le_pow_of_le_one zero_le h.su.le (by omega))
  exact odd j l

def normalized (Y : K[X]) (w : RowInput K) (u m : K) (i : Fin 7) :=
  data Y w i/u^b i/m^c i

theorem normalize (i : Fin 7) : A.valuation (normalized Y w u m i)≤1 := by
  let v := A.valuation
  rw [normalized,map_div₀,map_div₀,div_le_one₀ (v.pos_iff.mpr (pow_ne_zero _ h.mn)),
    div_le_iff₀ (v.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow,map_pow,mul_comm]
  exact h.major i

theorem attain : ∃ i, red A (normalized Y w u m i)≠0 := by
  obtain ⟨i,a⟩ := h.top
  refine ⟨i,?_⟩
  intro t
  have v := (red_vanish (h.normalize i)).mp t
  rw [normalized,map_div₀,map_div₀,div_lt_one₀ (A.valuation.pos_iff.mpr (pow_ne_zero _ h.mn)),
    div_lt_iff₀ (A.valuation.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow,map_pow,mul_comm] at v
  exact v.ne a

theorem visible :
    let r := red A
    let z := w.t⁻¹
    r (z*w.r/m)≠0 ∨ r (z^2*w.c/m)≠0 ∨ r (z*w.s/u^6/m)≠0 ∨
      r ((3*Y.coeff 29-8*w.b)/m)≠0 ∨ r ((3*Y.coeff 30-8*w.a)/u^6/m)≠0 ∨
      r (entry Y w/u^6/m)≠0 ∨ r (hOf Y (sectionT Y w)/u^6/m^2)≠0 := by
  obtain ⟨i,t⟩ := h.attain
  intro r z
  by_contra! p
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := p
  fin_cases i
  · exact t (by change r (z*w.r/u^0/m^1)=0;rw [pow_zero,div_one,pow_one,a0])
  · exact t (by change r (z^2*w.c/u^0/m^1)=0;rw [pow_zero,div_one,pow_one,a1])
  · exact t (by change r (z*w.s/u^6/m^1)=0;rw [pow_one,a2])
  · exact t (by change r ((3*Y.coeff 29-8*w.b)/u^0/m^1)=0;rw [pow_zero,div_one,pow_one,a3])
  · exact t (by change r ((3*Y.coeff 30-8*w.a)/u^6/m^1)=0;rw [pow_one,a4])
  · exact t (by change r (entry Y w/u^6/m^1)=0;rw [pow_one,a5])
  exact t a6

theorem tag (v : red A (w.t⁻¹*w.r/m)≠0 ∨ red A ((w.t⁻¹)^2*w.c/m)≠0) :
    A.valuation m=max (A.valuation (w.t⁻¹*w.r)) (A.valuation ((w.t⁻¹)^2*w.c)) ∧
    (red A ((w.t⁻¹)^2*w.c/m)=1 ∨ red A ((w.t⁻¹)^2*w.c/m)=0 ∧ red A (w.t⁻¹*w.r/m)=1) := by
  let ν := A.valuation
  let d := w.t⁻¹*w.r
  let q := (w.t⁻¹)^2*w.c
  have unit {a : K} (e : red A (a/m)≠0) (l : ν a≤ν m) : ν a=ν m := by
    refine l.eq_of_not_lt fun t => e ?_
    exact (reads.of_lt (show ν (a/m)<1 by rw [map_div₀,div_lt_one₀ (ν.pos_iff.mpr h.mn)];exact t)).2
  rcases h.qBound.lt_or_eq with sm|eq
  · have z : red A (q/m)=0 := (reads.of_lt (show ν (q/m)<1 by
      rw [map_div₀,div_lt_one₀ (ν.pos_iff.mpr h.mn)];exact sm)).2
    have r := unit (v.resolve_right (not_not.mpr z)) h.dBound
    have a : d=m := h.alt sm r
    refine ⟨((max_eq_left (sm.trans_eq r.symm).le).trans r).symm,Or.inr ⟨z,?_⟩⟩
    rw [show w.t⁻¹*w.r=m from a,div_self h.mn,red_one]
  have a : q=m := h.pick eq
  refine ⟨((max_eq_right (h.dBound.trans_eq eq.symm)).trans eq).symm,Or.inl ?_⟩
  rw [show (w.t⁻¹)^2*w.c=m from a,div_self h.mn,red_one]

#print axioms truncate
#print axioms normalize
#print axioms attain
#print axioms visible
#print axioms tag
end Context
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
