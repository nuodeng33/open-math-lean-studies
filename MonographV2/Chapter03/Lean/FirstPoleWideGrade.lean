import FirstPoleWideLayers
import FirstPoleError

/-! Keep an even bound and an odd bound on the two rescaled columns. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}
variable {T V W L P O : K[X]} {t c s r : K}
theorem Integral.layers (a : Integral v u T V W L P O) (hu : u≤1)
    {z d r h : K} (ht : v z≤1) (hd : v d≤1) (hr : v r≤u) (hh : v h≤1) :
    let g := parityGrade v u
    g.Good (base T V W L P O z d r) ∧ g.Good (linear T V W L P z d r h) := by
  obtain ⟨hg,hv,hw,hl,hp,ho⟩ := a
  let g := parityGrade v u
  have even {z : K} (a : v z ≤ 1) : g.pure 0 z := ⟨a, fun h => False.elim (by omega)⟩
  have ht0 : g.pure 0 z := even ht
  have he : g.pure 11 (P.coeff 11) := hp 11
  have hr1 : g.pure 1 r := ⟨hr.trans hu,fun _ => hr⟩
  have htwo : g.pure 0 2 := by
    rw [show (2:K)=1+1 by ring]
    exact g.add g.one g.one
  have h2 : g.Good 2 := by
    simpa only [map_ofNat] using g.constant htwo
  have hsq : g.Good (C (z^2)) := by
    rw [pow_two]
    exact g.constant (g.mul ht0 ht0)
  have hX : g.Good (X^2) := by
    have j : g.pure 2 1 := ⟨(map_one v).le,fun z => False.elim (by omega)⟩
    simpa using g.mono j
  have hH : g.Good (axis h) := g.good_add hX (g.constant (even hh))
  have heX : g.Good (C (P.coeff 11)*X) := by
    have j : g.pure 1 (P.coeff 11) := ⟨(hp 11).1,fun _ => (hp 11).2 (by decide)⟩
    simpa only [pow_one] using g.mono j
  have hB : g.Good (offset d r) :=
    g.good_add (by simpa only [pow_one] using g.mono hr1) (g.constant (even hd))
  have hA := g.good_add hw hB
  have hK := g.good_add hw (g.good_mul h2 hB)
  have jc : g.pure 0 (-(P.coeff 8-V.coeff 5*P.coeff 11)-r*P.coeff 11) := by
    have w : g.pure 0 (P.coeff 8) := g.period (by decide) (hp 8)
    have b : g.pure 0 (V.coeff 5*P.coeff 11) := g.period (by decide) (g.mul (hv 5) he)
    have c : g.pure 0 (r*P.coeff 11) := g.period (by decide) (g.mul hr1 he)
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact g.add (g.neg (g.add w (g.neg b))) (g.neg c)
  have j3 : g.pure 3 (-(P.coeff 11)) := g.period (by decide) (g.neg he)
  have hJ : g.Good (twist V P r) := g.good_add (g.mono j3) (g.constant jc)
  have hz := g.constant ht0
  have ht' := g.good_add (g.good_mul hz hg) hA
  constructor
  · exact g.good_sub (g.good_add (g.good_sub (g.good_sub (g.good_mul hsq ho)
      (g.good_mul hz (g.good_mul hA hp))) (g.good_mul hK hl))
      (g.good_mul (g.good_mul hB hB) hv)) (g.good_mul ht' hJ)
  exact g.good_sub (g.good_add (g.good_sub (g.good_sub
    (g.good_mul (g.good_mul (g.good_mul h2 hH) hB) hv)
    (g.good_mul hz (g.good_mul hH hp))) (g.good_mul (g.good_mul h2 hH) hl))
    (g.good_mul ht' heX)) (g.good_mul hH hJ)

#print axioms Integral.layers
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
