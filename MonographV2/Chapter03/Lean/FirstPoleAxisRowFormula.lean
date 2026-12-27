import FirstPoleJetTrace
import FirstPoleAxisQuiet
import FirstPoleAngles
import FirstPoleTheta

/-! Read the rescaled quartic correction and the odd determinant
directly from the two divisions. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000


variable {K : Type} [Field K] {A : ValuationSubring K} {ω : K}
namespace Tangent

theorem shift_data (hn : ω≠0) {V W : K[X]}
    (v1 : (parityGrade A.valuation (A.valuation ω)).Good V)
    (w1 : (parityGrade A.valuation (A.valuation ω)).Good W)
    {a p : K} (ha : A.valuation a≤1) :
    let U := C a*wbar V W+C p
    let v := view A ω V
    let k := view A ω W
    let f := shadow A ω
    (f U 0).natDegree≤2 ∧ (f U 0).coeff 2=red A a ∧
    (f U 0).coeff 1=red A a*(v 6-k 2) ∧
    f U 1=C (red A a*(v 5-k 1)) := by
  intro U v k f
  have cap : U.natDegree≤4 := bound_add_same
    ((natDegree_C_mul_le ..).trans (wbar_top V W).degree.le) (by rw [natDegree_C];decide)
  have e (i : ℕ) (hi : 0 < i) : U.coeff i=a*(wbar V W).coeff i := by
    unfold U
    rw [coeff_add,coeff_C_mul,coeff_C,ite_eq_right (by omega),add_zero]
  have c : (wbar V W).coeff 2=V.coeff 6-W.coeff 2 := by
    rw [wbar,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have d : (wbar V W).coeff 1=V.coeff 5-W.coeff 1 := by
    rw [wbar,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have x : reads A (V.coeff 6) (v 6) := reads.even v1 (by decide)
  have y : reads A (W.coeff 2) (k 2) := reads.even w1 (by decide)
  have r : reads A (V.coeff 5/ω) (v 5) := reads.odd hn v1 (by decide)
  have s : reads A (W.coeff 1/ω) (k 1) := reads.odd hn w1 (by decide)
  have z := reads.of_le ha
  refine ⟨shadow_degree (by omega),?_,?_,?_⟩
  · rw [shadow_coeff]
    change view A ω U 4=_
    rw [view,e 4 (by decide),(wbar_top V W).top,mul_one,layer_even _ _ (by decide)]
  · rw [shadow_coeff]
    change view A ω U 2=_
    rw [view,e 2 (by decide),c,layer_even _ _ (by decide)]
    exact (z.mul (x.sub y)).2
  ext i
  rw [shadow_coeff,coeff_C]
  by_cases h : i=0
  · subst i
    rw [ite_eq_left rfl]
    change view A ω U 1=_
    rw [view,e 1 (by decide),d,layer_odd _ _ (by decide),mul_div_assoc,sub_div]
    exact (z.mul (r.sub s)).2
  rw [ite_eq_right h,view]
  have l : U.coeff (2*i+1)=0 := by
    by_cases y : i=1
    · subst i
      rw [e _ (by decide)]
      have top : (wbar V W).coeff 3=0 := (wbar_top V W).prev (by decide)
      rw [show 2*1+1=3 by decide,top,mul_zero]
    exact coeff_eq_zero_above cap (by omega)
  rw [l,layer_zero]

theorem theta_data (hn : ω≠0) {Y T : K[X]}
    (v1 : (parityGrade A.valuation (A.valuation ω)).Good (vOf Y T))
    (w1 : (parityGrade A.valuation (A.valuation ω)).Good (wOf Y T)) :
    let v := view A ω (vOf Y T)
    let k := view A ω (wOf Y T)
    reads A (hOf Y T/ω) (v 3-v 6*k 1-v 5*k 2+2*k 2*k 1) := by
  intro v k
  let V := vOf Y T
  let W := wOf Y T
  have a : reads A (V.coeff 6) (v 6) := reads.even v1 (by decide)
  have b : reads A (V.coeff 5/ω) (v 5) := reads.odd hn v1 (by decide)
  have c : reads A (V.coeff 3/ω) (v 3) := reads.odd hn v1 (by decide)
  have h : reads A (W.coeff 2) (k 2) := reads.even w1 (by decide)
  have m : reads A (W.coeff 1/ω) (k 1) := reads.odd hn w1 (by decide)
  let H := hOf Y T/ω
  have hh : reads A H (v 3-v 6*k 1-v 5*k 2+2*k 2*k 1) := by
    rw [show H=V.coeff 3/ω-V.coeff 6*(W.coeff 1/ω)-
         V.coeff 5/ω*W.coeff 2+2*W.coeff 2*(W.coeff 1/ω) by
         unfold H hOf V W
         ring]
    exact ((c.sub (a.mul m)).sub (b.mul h)).add (h.twice.mul m)
  exact hh

#print axioms shift_data
#print axioms theta_data
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
