import FirstPoleWideOriginal

/-! After projection both products with an offset have only one additional term. It retains the independent linear shift. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

theorem lower_cube (V W : K[X]) (hw : Centered W 4) (t z d r : K) (e : z*t=1)
    (i : ℕ) (hi : 4 < i ∨ i=3) :
    let B := offset d (z*r)
    t*cut V i ((W+2*B)*(W+B))=t*cut V i (W*W)+3*r*W.coeff (i-1) := by
  intro B
  have h : lowSpace W := ⟨hw.degree.le,hw.prev (by decide)⟩
  have hh : lowSpace (B*B) := by
    have deg : B.natDegree≤1 := by unfold B offset;compute_degree!
    have sq : (B*B).natDegree≤2 := natDegree_mul_le.trans (add_le_add deg deg)
    exact ⟨sq.trans (by decide),coeff_eq_zero_above sq (by decide)⟩
  have x : cut V i (X*W)=W.coeff (i-1) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    have a : (X*W).coeff 8=0 := by
      change (X*W).coeff (7+1)=0
      rw [coeff_X_mul,coeff_eq_zero_above hw.degree.le (by decide)]
    rw [cut,a,zero_mul,sub_zero,coeff_X_mul,Nat.succ_sub_one]
  have m : cut V i (B*W)=z*r*W.coeff (i-1) := by
    rw [show B*W=C (z*r)*(X*W)+C d*W by unfold B offset;rw [add_mul,mul_assoc],
      cut_add,cut_scale,x,cut_scale,cut_below V i hi h,mul_zero,add_zero]
  have p : (W+2*B)*(W+B)=W*W+C 3*(B*W)+C 2*(B*B) := by
    simp only [map_ofNat]
    ring
  rw [p,cut_add,cut_add,cut_scale,cut_scale,m,cut_below V i hi hh]
  linear_combination 3*r*W.coeff (i-1)*e

theorem lower_square (V W : K[X]) (t z d r h : K) (e : z*t=1)
    (i : ℕ) (hi : 4 < i ∨ i=3) :
    let B := offset d (z*r)
    t*cut V i (axis h*(3*W+4*B))=3*t*cut V i (axis h*W)+
      4*r*(if i=3 then 1 else 0) := by
  intro B
  have x : cut V i (X*axis h)=if i=3 then 1 else 0 := by
    rw [show X*axis h=X^3+C h*X by unfold axis;ring,cut_add]
    have g : lowSpace (C h*X) := by
      constructor
      · compute_degree!
      simp
    rw [cut_below V i hi g,add_zero]
    simp only [cut,coeff_X_pow,ite_eq_right (by decide : (8:ℕ)≠3),zero_mul,sub_zero]
  have m : cut V i (B*axis h)=z*r*(if i=3 then 1 else 0) := by
    rw [show B*axis h=C (z*r)*(X*axis h)+C d*axis h by unfold B offset;rw [add_mul,mul_assoc],
      cut_add,cut_scale,x,cut_scale,cut_axis V i hi h,mul_zero,add_zero]
  have p : axis h*(3*W+4*B)=C 3*(axis h*W)+C 4*(B*axis h) := by
    simp only [map_ofNat]
    ring
  rw [p,cut_add,cut_scale,cut_scale,m]
  linear_combination 4*r*(if i=3 then 1 else 0)*e

#print axioms lower_cube
#print axioms lower_square
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
