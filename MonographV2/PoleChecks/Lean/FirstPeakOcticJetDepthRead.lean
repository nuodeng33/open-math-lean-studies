import FirstPeakOcticJetQuarticUnit
import FirstPeakOcticLabelsDeep

/-! Bounded polynomial sampling also controls the first divided difference at an arbitrary integral argument. No root of either of the two coefficients is required. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (unit : ∀ n : ℕ, n≠0 → v (n:K)=1)

include unit in
omit [CharZero K] in
theorem slope (f : K[X]) (b : ∀ x, v x≤1 → v (f.eval x)≤1) (t : K) (h : v t≤1) :
    ∃ c, v c≤1 ∧ f.eval t=f.eval 0+t*c := by
  have r : X-C (0:K) ∣ f-C (f.eval 0) := dvd_iff_isRoot.mpr (by
    rw [Polynomial.IsRoot.def,eval_sub,eval_C,sub_self])
  rw [map_zero,sub_zero] at r
  obtain ⟨g,e⟩ := r
  have iden (x : K) : f.eval x-f.eval 0=x*g.eval x := by
    have a := congrArg (fun p => Polynomial.eval x p) e
    simpa only [eval_sub,eval_C,eval_mul,eval_X] using a
  refine ⟨g.eval t,?_,?_⟩
  · by_contra! u
    apply lt_irrefl (v (g.eval t))
    apply sampling v unit _ h g
    intro i hi
    have k := unit i hi
    have a := v.map_sub_le (b _ k.le) (b _ (by rw [map_zero];exact zero_le))
    rw [iden,map_mul,k,one_mul] at a
    exact a.trans_lt u
  linear_combination iden t

variable (y : K[X]) (w : RowInput K) (a b : K)
def main (k d l : K) (i : Fin 7) :=
  actual y w 1 l k d i/Paired.factor a b (bottom i)

theorem represent (k d : K) (i : Fin 7) :
    ∃ p : K[X], ∀ u, p.eval u=main y w a b k d u i := by
  let q := anchor y w a b
  let B := Paired.factor a b (bottom i)
  let P := QuarticPole.polynomial y w q 0 B k d 1 X i
  let Q := roof (InverseX.extendPoint q) 1 X (C k) (C d) 0 i
  refine ⟨C ((54:K)⁻¹)*(P+Q),?_⟩
  intro u
  let f := evalRingHom u
  have e (x : K) : f (C x)=x := eval_C
  have m : move f (InverseX.extendPoint q)=q := by simp only [Paired.move,InverseX.extendPoint,e]
  have h : Q.eval u=roof q 1 u k d 0 i := by
    change f (roof (InverseX.extendPoint q) 1 X (C k) (C d) 0 i)=_
    rw [roof_map,m,map_one,show f X=u from eval_X,e,e,map_zero]
  have p : P.eval u=reference y w q 0 B 1 u k d i := by
    unfold P;rw [QuarticPole.sample_poly,eval_one,eval_X]
  rw [eval_mul,eval_C,eval_add,p,h,reference,sub_add_cancel,main]
  unfold B
  ring

#print axioms slope
#print axioms represent
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Use the actual two highest centered components as representatives. Their scales agree with the selected scales on the remaining large-constant region. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b x : K}

structure Data (A : ValuationSubring K) (y : K[X]) (w : RowInput K) (ρ a b x : K) : Prop where
  model : Model A.valuation y w
  hd : w.d=1
  large : 1<A.valuation w.t
  pole : 1<A.valuation ((w.t⁻¹)^2*w.c)
  chosen : Selected A y w ρ a b
  basis : Basis A y w ρ a b
  even : a=Force.evenHead y w
  odd : b=Force.oddHead y w
  bound : Incoming A y w a b x
  far : FarLimit (reduce A (view y w a b x)) (red A (η y w/(a*b)))

variable [Algebra PencilField K] (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (m : Model A.valuation y w)
    (hd : w.d=1) (ht : 1<A.valuation w.t)

include hc source p m hd ht in
theorem rebase (deep : Deep A y w ρ) :
    ∃ x, Data A y w ρ (Force.evenHead y w) (Force.oddHead y w) x := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨u,a,b,_,e,i,g⟩ := deep
  obtain ⟨s,t,_,_⟩ := far_sizes (selected_basis e p) i g
  have d : Selected A y w ρ (Force.evenHead y w) (Force.oddHead y w) := by
    rw [Selected,s,t]
    exact e
  obtain ⟨x,j,k⟩ := QuarticPole.far hc source p m hd ht d u
  exact ⟨x,m,hd,ht,u,d,selected_basis d p,rfl,rfl,j,k⟩

namespace Data
variable (d : Data A y w ρ a b x)
include d
omit [Algebra PencilField K] in
theorem nonzero : a≠0 ∧ b≠0 ∧ w.t≠0 ∧ w.c≠0 := by
  have c := A.valuation.pos_iff.mp (zero_lt_one.trans d.pole)
  exact ⟨A.valuation.pos_iff.mp d.basis.sizes.up,A.valuation.pos_iff.mp d.basis.sizes.vp,
    A.valuation.pos_iff.mp (zero_lt_one.trans d.large),right_ne_zero_of_mul c⟩

omit [Algebra PencilField K] in
theorem inv : A.valuation w.t⁻¹<1 ∧ A.valuation (w.t^2/w.c)<1 := by
  constructor
  · rw [map_inv₀];exact inv_lt_one_of_one_lt₀ d.large
  have c := inv_lt_one_of_one_lt₀ d.pole
  rw [←map_inv₀,mul_inv,←inv_pow,inv_inv,←div_eq_mul_inv] at c
  exact c

omit [Algebra PencilField K] in
theorem units : (view y w a b x).a=1 ∧ (view y w a b x).b=1 := by
  change Force.evenHead y w/a=1 ∧ Force.oddHead y w/b=1
  rw [←d.even,←d.odd,div_self d.nonzero.1,div_self d.nonzero.2.1]
  exact ⟨rfl,rfl⟩
end Data

#print axioms rebase
#print axioms Data.nonzero
#print axioms Data.inv
#print axioms Data.units
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! All transformed low rows are bounded at every integral sampling parameter, with the exact residual values on the deep face. This supplies a uniform bound on their first differences. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b x z k d : K}

omit [CharZero K] in
theorem take_row [CharZero (ResidueField A)] {s r : K} {q : ResidueField A}
    (h : A.valuation (54*s-r)<1) (p : reads A r q)
    (unit : A.valuation 54=1) : reads A s (q/54) := by
  have t := (reads.of_lt h).add p
  rw [sub_add_cancel,zero_add] at t
  have b := t.1
  rw [map_mul,unit,one_mul] at b
  have m : reads A 54 54 := by
    have g : reads A (A.subtype 54) (residue A 54) := read_scalar (A:=A) 54
    rw [map_ofNat,map_ofNat] at g
    exact g
  have l := m.mul (reads.of_le b)
  refine ⟨b,(eq_div_iff (by norm_num)).mpr ?_⟩
  rw [mul_comm,←l.2,t.2]

namespace Data
variable (D : Data A y w ρ a b x)
include D
theorem exact_main : (∀ i, main y w a b (w.t^2/w.c) 1 w.t⁻¹ i=0) := by
  intro i
  have nt := D.nonzero.2.2.1
  have nc := D.nonzero.2.2.2
  have k := actual_zero (z:=1) (l:=w.t⁻¹) (d:=1) (k:=w.t^2/w.c)
    D.model (by rw [one_mul,inv_mul_cancel₀ nt]) (by field_simp) i
  simp only [one_mul] at k
  rw [main,k,zero_div]

variable [Algebra PencilField K] [CharZero (ResidueField A)]
    (hc : CenteredAtZero A.valuation)
include hc
theorem read_main (hz : A.valuation z≤1) (hk : A.valuation k≤1)
    (hd : A.valuation d≤1) (i : Fin 7) :
    reads A (main y w a b k d z i)
      (roof (reduce A (view y w a b x)) 1 (red A z) (red A k) (red A d) 0 i/54) := by
  let v := A.valuation
  let q := view y w a b x
  let J := η y w/(a*b)
  have h : v J≤1 := by
    unfold J
    rw [map_div₀,map_mul,div_le_one₀ (mul_pos D.basis.sizes.up D.basis.sizes.vp)]
    exact D.bound.bound
  have t := all_reference hc D.basis D.model.center D.hd D.bound.bound (map_one _).le hz hk hd i
  have qeq : roof (anchor y w a b) 1 z k d J i=roof q 1 z k d J i := by
    fin_cases i <;> rfl
  rw [reference,mul_div_assoc,qeq] at t
  have u : v 54=1 := by simpa using hc.integer_unit 54 (by decide)
  apply take_row t _ u
  let p := integralPoint q D.bound.fit
  let Z := liftTo A z hz
  let B := liftTo A k hk
  let T := liftTo A d hd
  let E := liftTo A J h
  have seen : red A J=0 := D.far.2.2.2.2.2.2.1
  have r : reads A (A.subtype (roof p 1 Z B T E i)) (residue A (roof p 1 Z B T E i)) :=
    read_scalar (A:=A) (roof p 1 Z B T E i)
  rw [roof_map,roof_map,map_one,map_one] at r
  unfold p at r
  rw [up,down,←red_of,←red_of,←red_of,←red_of] at r
  change reads A _ (roof (reduce A q) 1 (red A z) (red A k) (red A d) (red A J) i) at r
  rw [seen] at r
  exact r

theorem divide_main (hz : A.valuation z≤1) (hk : A.valuation k≤1)
    (hd : A.valuation d≤1) (i : Fin 7) :
    ∃ c, A.valuation c≤1 ∧
      main y w a b k d z i=main y w a b k d 0 i+z*c := by
  obtain ⟨p,e⟩ := represent y w a b k d i
  have h (t : K) (ht : A.valuation t≤1) : A.valuation (p.eval t)≤1 := by
    rw [e]
    exact (D.read_main hc ht hk hd i).1
  obtain ⟨c,k0,q⟩ := slope hc.integer_unit p h _ hz
  rw [e,e] at q
  exact ⟨c,k0,q⟩
end Data

#print axioms take_row
#print axioms Data.exact_main
#print axioms Data.read_main
#print axioms Data.divide_main
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
