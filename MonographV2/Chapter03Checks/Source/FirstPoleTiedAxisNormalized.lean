import FirstPoleTiedAxisCertified
import FirstPoleTiedTests

/-! The original nonsquare condition survives only for the distinguished ratio. Here that ratio is the fourth coordinate. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K}

theorem ground_rows (V : Valuation K Γ) (w : Fin 11 → K) (bound : ∀ i,V (w i)≤1)
    (p : List Term) (e : evalTerms p w=0) : evalTerms p (ground V ∘ w)=0 := by
  let A := V.valuationSubring
  let y : Fin 11 → A := fun i => ⟨w i,bound i⟩
  have r : ground V ∘ w=residue A ∘ y := funext fun i => ground_lift V (y i)
  have h : evalTerms p y=0 := by
    apply A.subtype_injective
    rw [evalTerms_map,map_zero]
    exact e
  rw [r,←evalTerms_map,h,map_zero]

theorem bounded_top (p : Chart V true true R S z) (hu : V (z 7)≤1) (hc : V (z 8)<1) :
    ∀ i,V (topPoint R S z i)≤1 := by
  intro i
  fin_cases i
  · exact p.t.le
  · exact p.r.le
  · exact p.bound 2 (by decide) (by decide)
  · exact p.bound 3 (by decide) (by decide)
  · exact p.bound 4 (by decide) (by decide)
  · exact p.bound 5 (by decide) (by decide)
  · exact p.bound 6 (by decide) (by decide)
  · exact hu
  · exact hc.le
  · exact p.bound 9 (by decide) (by decide)
  · exact p.bound 10 (by decide) (by decide)

theorem limited [CharP (ResidueField V.valuationSubring) 31] (p : Chart V true true R S z)
    (x : z 5=1) (a : z 0=1) (b : z 1=1)
    (d : V (z 2)<1) (u : V (z 7)≤1) (t : V (z 6)<1) (c : V (z 8)<1) :
    let y := ground V ∘ topPoint R S z
    y 7=0 ∧ ((y 3=11 ∧ y 4=14 ∧ y 9=0 ∧ y 10=5) ∨
      (y 3=14 ∧ y 4=11 ∧ y 9=5 ∧ y 10=0)) := by
  let y := topPoint R S z
  have h := topEquations y (top_system_zero a b p.eq)
  have he (j : Fin 11) := ground_rows V y (bounded_top p u c) (topTable j) (h j)
  have hx : ground V (z 5)=1 := by rw [x,ground_one]
  have hb : initialX.valid (Sparse.vec 1 1 (ground V ∘ y)) :=
    at_origin _ (ground_small V p.t) (ground_small V p.r) (ground_small V d)
      (ground_small V t) (ground_small V c) hx
  let f : V.valuationSubring := ⟨z 3,p.bound 3 (by decide) (by decide)⟩
  have hr : (f:K)=z 3/(z 0*z 5) := by rw [a,x,one_mul,div_one]; rfl
  apply initial_cases _ hb he
  change (2*ground V (f:K)+8)^2≠6
  rw [ground_lift]
  exact p.guard f hr

#print axioms ground_rows
#print axioms bounded_top
#print axioms limited
end
end MultiplicationBudget.BReflection.Balanced.Blowup
