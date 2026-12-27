import FirstPoleColumnShift
import FirstPoleGradedPair

/-! Projected rows after taking the two residue components. The first
division controls the remainder at a finite constant, and the second
division controls P at a pole of the constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2190000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K} {ω : K}

def projectedAt (A : ValuationSubring K) (ω : K) (V U : K[X]) :=
  ∀ i, 4 < i ∨ i=3 → view A ω U i = view A ω U 8 * view A ω V i

theorem pure_cut {V U : K[X]}
    (v : (parityGrade A.valuation (A.valuation ω)).Good V)
    (u : (parityGrade A.valuation (A.valuation ω)).Good U) (j : ℕ) :
    (parityGrade A.valuation (A.valuation ω)).pure j (cut V j U) := by
  let g := parityGrade A.valuation (A.valuation ω)
  rw [cut,sub_eq_add_neg]
  exact g.add (u j) (g.neg (g.period (by omega) (g.mul (u 8) (v j))))

theorem projected_of_layer {V U : K[X]} (hn : ω≠0) (hs : A.valuation ω<1)
    (v : (parityGrade A.valuation (A.valuation ω)).Good V)
    (u : (parityGrade A.valuation (A.valuation ω)).Good U)
    (zero : ∀ j, 4 < j ∨ j=3 → layer A ω j (cut V j U) = 0) :
    projectedAt A ω V U := by
  let g := parityGrade A.valuation (A.valuation ω)
  intro j hj
  have eq := zero j hj
  have c : g.pure j (U.coeff 8*V.coeff j) := g.period (by omega) (g.mul (u 8) (v j))
  rw [cut,layer_sub hn (u j) c] at eq
  have hv : layer A ω j (U.coeff 8*V.coeff j) =
      layer A ω (8+j) (U.coeff 8*V.coeff j) := by
    rw [layer,layer,show (8+j)%2=j%2 by omega]
  rw [hv,layer_mul hn hs (u 8) (v j),ite_eq_right (by omega)] at eq
  exact sub_eq_zero.mp eq

theorem projected_odd {V U : K[X]} (q : projectedAt A ω V U) :
    ∃ h : ResidueField A,
    shadow A ω U 1=C (view A ω U 8)*shadow A ω V 1+C h := by
  refine ⟨view A ω U 1 - view A ω U 8*view A ω V 1,?_⟩
  ext i
  rw [coeff_add,coeff_C_mul,coeff_C,shadow_coeff,shadow_coeff]
  by_cases h : i=0
  · subst i
    rw [ite_eq_left rfl]
    simp only [mul_zero,zero_add]
    ring
  rw [ite_eq_right h,add_zero]
  exact q _ (by omega)

theorem projected_even {V U : K[X]} (q : projectedAt A ω V U)
    (n : ℕ) (hn : 2<n) :
    (shadow A ω U 0).coeff n=view A ω U 8*(shadow A ω V 0).coeff n := by
  rw [shadow_coeff,shadow_coeff]
  exact q _ (by omega)

#print axioms projected_of_layer
#print axioms projected_odd
#print axioms projected_even
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
