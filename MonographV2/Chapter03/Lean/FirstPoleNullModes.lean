import FirstPolePrimal
import FirstPoleCensus
import FirstPoleDegreeCut

/-! Exclude all constant odd variations at an integral last factor.
There is no restriction on x, u or the ramification index. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 25500

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ω : K}

theorem odd_variation_degree (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hd : A.valuation (origInput x.val).c≤1) (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (hs : A.valuation ω<1) (large : A.valuation (parameter K)<A.valuation ω) :
    let T := AffineB.twelfth x.val
    0 < (shadow A ω T 1).natDegree ∧ (shadow A ω T 1).natDegree≤4 := by
  let : CharZero (ResidueField A) := residual_charZero hc
  let T := AffineB.twelfth x.val
  let Y := AffineB.F x.val
  let V := vOf Y T
  let P := pOf Y T
  let R := Y%ₘT
  let f := shadow A ω
  have ht' : Centered T 12 := AffineB.twelfth_top _
  have hv : Centered V 8 := v_top (AffineB.F_top _) ht'
  obtain ⟨mt,nt,dt⟩ := shadow_center (A:=A) (ω:=ω) (n:=6) ht' (by decide)
  obtain ⟨mv,nv,dv⟩ := shadow_center (A:=A) (ω:=ω) (n:=4) hv (by decide)
  refine ⟨Nat.pos_of_ne_zero ?_,dt⟩
  intro h
  have tr := freeFactor_equations hc x ht h4 hd hn he hs
  dsimp only at tr
  rw [freeFactor_actual] at tr
  obtain ⟨_,_,even,odd⟩ := tr
  change f Y 0=f R 0+f T 0*f P 0+f T 0*f T 0*f V 0 at even
  change f Y 1=f R 1+f T 1*f P 0+f T 0*f P 1+2*f T 0*f T 1*f V 0+
    f T 0*f T 0*f V 1 at odd
  have z : f Y 1=0 := shadow_zero_of_small hn
    (target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl) large
  rw [z] at odd
  have hp : P.natDegree < 12 := p_bound ht'
  have p0 : (f P 0).natDegree ≤ 5 := shadow_degree hp
  have p1 : (f P 1).natDegree ≤ 5 := shadow_degree (Nat.lt_trans hp (by decide))
  have hr : projectedAt A ω V R := visible_remainder hc x ht h4 hd hn he hs
  obtain ⟨b,hb⟩ := projected_odd hr
  have nz := (target_hidden_division hc x ht h4 hd hn he hs large).1
  have pc := (constant_variation nt nv p0 dv p1 nz h hb odd).2
  have rem (n : ℕ) (hn : 2 < n) : (f R 0).coeff n=(f R 0).coeff 4*(f V 0).coeff n := by
    have h8 : (f R 0).coeff 4=view A ω R 8 := shadow_coeff _ _ _
    rw [h8]
    exact projected_even hr n hn
  obtain ⟨y,hy⟩ := even_fifteen mt nt mv nv pc rem
  apply even_few hc x ω y (by decide)
  change written _ (f Y 0)
  rw [even]
  exact hy

#print axioms odd_variation_degree
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
