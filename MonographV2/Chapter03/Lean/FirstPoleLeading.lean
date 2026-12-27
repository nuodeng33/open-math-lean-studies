import FirstPoleQTerms
import FirstPoleRead
import SecondPoleLinkCubicOriginal

/-! Leading directions of the three original quotient slots. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K}

theorem top_three {Y T : K[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let R := shiftR3 Q V U
    R.coeff 6=V.coeff 6-2*W.coeff 2 ∧
    R.coeff 5=V.coeff 5-2*W.coeff 1 ∧
    R.coeff 3=2*U.coeff 1*U.coeff 2-V.coeff 3 ∧
    U.coeff 2=V.coeff 6-W.coeff 2 ∧ U.coeff 1=V.coeff 5-W.coeff 1 ∧
    Y.coeff 29=3*V.coeff 5+2*W.coeff 1 := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  have hQ : Centered Q 20 := div_centered hy ht (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have q := finite_centered_div_offset23 hy ht (by decide) (by decide)
  have v := finite_centered_div_offset23 hQ ht (by decide) (by decide)
  have w := finite_centered_div_offset23 ht hv (by decide) (by decide)
  change Q.coeff 18=Y.coeff 30-T.coeff 10 ∧ Q.coeff 17=Y.coeff 29-T.coeff 9 at q
  change V.coeff 6=Q.coeff 18-T.coeff 10 ∧ V.coeff 5=Q.coeff 17-T.coeff 9 at v
  change W.coeff 2=T.coeff 10-V.coeff 6 ∧ W.coeff 1=T.coeff 9-V.coeff 5 at w
  have u2 : U.coeff 2=V.coeff 6-W.coeff 2 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have u1 : U.coeff 1=V.coeff 5-W.coeff 1 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have h := second_finite_reciprocal_leading hQ hv hu (T.coeff 10) (T.coeff 9) (Y.coeff 30)
    (Y.coeff 29) q.1 q.2 (by rw [v.1,q.1];ring) (by rw [v.2,q.2];ring)
    (by rw [u2,w.1,v.1,q.1];ring) (by rw [u1,w.2,v.2,q.2];ring)
  dsimp only
  refine ⟨?_,?_,h.2.2,u2,u1,?_⟩
  · rw [h.1,w.1,v.1,q.1]
    ring
  · rw [h.2.1,w.2,v.2,q.2]
    ring
  rw [w.2,v.2,q.2]
  ring

/-- An integral representative with specified value in the residue field. -/
def reads (A : ValuationSubring K) (u : K) (t : ResidueField A) :=
  A.valuation u≤1 ∧ red A u=t

namespace reads
variable {x y : K} {a b : ResidueField A}

theorem of_le (h : A.valuation x≤1) : reads A x (red A x) := ⟨h,rfl⟩

theorem of_lt (h : A.valuation x<1) : reads A x 0 := ⟨h.le,(red_vanish h.le).mpr h⟩

theorem mul (h : reads A x a) (k : reads A y b) : reads A (x*y) (a*b) :=
  ⟨Six.times_bounded A.valuation h.1 k.1,by rw [red_mul h.1 k.1,h.2,k.2]⟩

theorem add (h : reads A x a) (k : reads A y b) : reads A (x+y) (a+b) :=
  ⟨A.valuation.map_add_le h.1 k.1,by rw [red_add h.1 k.1,h.2,k.2]⟩

theorem sub (h : reads A x a) (k : reads A y b) : reads A (x-y) (a-b) :=
  ⟨A.valuation.map_sub_le h.1 k.1,by rw [red_sub h.1 k.1,h.2,k.2]⟩

theorem twice (h : reads A x a) : reads A (2*x) (2*a) := by
  rw [two_mul,two_mul]
  exact h.add h

theorem at_grade {τ : K} (hn : τ≠0) {P : K[X]}
    (p : (parityGrade A.valuation (A.valuation τ)).Good P) (i : ℕ) :
    reads A (P.coeff i/τ^(i%2)) (view A τ P i) := of_le (rescale_le hn (p i))

end reads
#print axioms top_three
#print axioms reads.at_grade
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
