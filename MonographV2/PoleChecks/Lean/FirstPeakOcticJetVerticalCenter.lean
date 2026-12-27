import FirstPeakOcticJetVerticalRegularHigh
import FirstPeakOcticJetVerticalCrossEnd

/-! At a pole of the constant the half-difference is small, the quotient constant is integral, and its residual value is twice the quartic coordinate. The low displacements vanish at their companion scales. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {q : Point K} {u d : K}

omit [CharZero K] in
theorem wall_reduce (b : Integral A q)
    (h : ∀ i : Fin 11, A.valuation (wall q i)<1) : Paired.Closed (reduce A q) := by
  intro i
  have t : residue A (wall (integralPoint q b) i)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype _)<1
    rw [wall_map,up]
    exact h i
  rw [wall_map,down] at t
  exact t

omit [CharZero K] in
theorem change_quotient (b : Integral A q) (hu : A.valuation u≤1) (hd : A.valuation d≤1) :
    Integral A (Paired.atU q u d) :=
  ⟨b.ix,b.it,b.ic,hd,hu,b.ia,b.iF,b.iS,b.ib,b.ig,b.ir,b.iN,b.iP,b.iQ,b.iL,b.iZ⟩

theorem center {r : Point K} (live : r.v≠0 ∨ r.u≠0)
    (a : Oriented r) (e : Paired.Closed r) :
    r.v≠0 ∧ r.x=0 ∧ r.u=2*r.t*r.v ∧ r.s=0 ∧ r.r=0 := by
  obtain ⟨s,t⟩ := displacements e
  rcases a with ⟨l,ax⟩|⟨p,q,d,ax⟩
  · have f := primary e live ax l
    exact ⟨f.units.2,f.center.1,f.center.2,s,t⟩
  have f := primary (opposite e p q d) live ax rfl
  exact ⟨f.units.2,f.center.1,f.center.2,s,t⟩

variable [Algebra PencilField K]
    {y : K[X]} {w : RowInput K} {ρ a b : K}
    (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (e : Selected A y w ρ a b)
    (m : Model A.valuation y w) (hd : w.d=1)
    (ht : A.valuation w.t≤1) (cp : 1<A.valuation w.c)
include hc source p e m hd ht cp

theorem at_infinity :
    let v := A.valuation
    v w.x<1 ∧ v w.u≤1 ∧ v (w.u-2*w.t)<1 ∧ v (w.s/a)<1 ∧ v (w.r/b)<1 ∧
      Paired.Closed (reduce A (Paired.atU (pin y w a b) w.u 1)) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let q := pin y w a b
  have z := selected_basis e p
  have x : v w.x≤1 := le_of_not_gt (fun pole =>
    PoleC.impossible hc source p e m hd ht pole cp)
  have zer : v 0≤1 := by rw [map_zero];exact zero_le
  have fit : Free A (slot w 0 0) := ⟨x,ht,zer,zer⟩
  have qb : Integral A q := chart_bounds hc source (slot_basis z 0 0) fit
  have sel : Selected A y (slot w 0 0) ρ a b := e
  obtain ⟨u,d,hu,hv,l,cu,ou,k⟩ := high_samples hc z m hd x
  have h : Integral A (Paired.atU q u d) := change_quotient qb hu hv
  have c54 : v 54=1 := by simpa using hc.integer_unit 54 (by decide)
  have closed : Paired.Closed (reduce A (Paired.atU q u d)) := by
    apply wall_reduce h
    intro i
    by_cases lo : i.val<4
    · rw [wall_high _ _ lo,map_mul,c54,one_mul]
      exact k i lo
    rw [wall_unused _ _ _ _ (by omega),wall_low _ _ (by omega),map_mul,c54,one_mul]
    exact low_samples hc z m hd x ht source cp i (by omega)
  have live : red A d≠0 ∨ red A u≠0 := by
    rcases l with t|t
    · exact .inl (fun j => t.ge.not_gt ((red_vanish hv).mp j))
    exact .inr (fun j => t.ge.not_gt ((red_vanish hu).mp j))
  have dir : Oriented (reduce A (Paired.atU q u d)) := active hc source p sel fit
  obtain ⟨nz,x0,uh,s0,r0⟩ := center live dir closed
  have ul : v w.u≤1 := le_of_not_gt (fun g => nz ((red_vanish hv).mpr (cu g)))
  obtain ⟨u0,d0⟩ := ou ul
  change red A u=2*red A w.t*red A d at uh
  rw [u0,d0,red_one,mul_one] at uh
  have read := (reads.of_le ul).sub (reads.of_le ht).twice
  rw [uh,sub_self] at read
  exact ⟨(red_vanish x).mp x0,ul,(red_vanish read.1).mp read.2,
    (red_vanish qb.iS).mp s0,(red_vanish qb.ir).mp r0,by rw [u0,d0] at closed;exact closed⟩

#print axioms wall_reduce
#print axioms center
#print axioms at_infinity
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
