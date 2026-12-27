import FirstPoleRadical

/-! The top entries of L and all positive entries of V agree in
the two gauges. The independent displacements still occur in
the lower coefficients. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2160000
set_option maxRecDepth 20000

variable {K : Type} [Field K] [CharZero K]

theorem free_difference (z : AffineB.Labels K) (d : K) :
    let w := origInput z
    let Y := AffineB.F z
    let T := sectionT Y w
    let D := freeFactor z d
    vOf Y D=vOf Y T-C (2*w.t) ∧ wOf Y D=wOf Y T ∧
    lOf Y D=lOf Y T+C (3*w.t)*wOf Y T+small d w.s w.r ∧
    (pOf Y D).coeff 11=(pOf Y T).coeff 11 := by
  intro w Y T D
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  obtain ⟨a,b,_,_,e,_,_⟩ := gauge_shift hy ok.cent ok.L7 w.t d w.s w.r
  change vOf Y D=vOf Y T-C (2*w.t) at a
  change wOf Y D=wOf Y T at b
  refine ⟨a,b,?_,e⟩
  have f : T=lOf Y T+vOf Y T*wOf Y T := (modByMonic_add_div _ _).symm
  have g : D=lOf Y D+vOf Y D*wOf Y D := (modByMonic_add_div _ _).symm
  have t : D=T+C w.t*wOf Y T+small d w.s w.r := by
    change T+C w.t*wOf Y T+C w.s*X^2+C w.r*X+C d = _
    unfold small
    ring
  rw [a,b] at g
  simp only [map_mul,map_ofNat] at g ⊢
  linear_combination t+f-g

theorem free_upper_entries (z : AffineB.Labels K) (d : K) :
    let w := origInput z
    let Y := AffineB.F z
    let T := sectionT Y w
    let D := freeFactor z d
    (∀ i, 0 < i → (vOf Y D).coeff i=(vOf Y T).coeff i) ∧
    (∀ i, 4 < i ∨ i=3 → (lOf Y D).coeff i=(lOf Y T).coeff i) ∧
    (lOf Y D).natDegree≤6 := by
  intro w Y T D
  obtain ⟨a,_,c,_⟩ := free_difference z d
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hw : Centered (wOf Y T) 4 := w_top hy ok.cent
  have l (i : ℕ) (hi : 4 < i ∨ i=3) : (lOf Y D).coeff i=(lOf Y T).coeff i := by
    have b : (wOf Y T).coeff i=0 := by
      rcases hi with h|rfl
      · exact coeff_eq_zero_above hw.degree.le h
      exact hw.prev (by decide)
    change lOf Y D=lOf Y T+C (3*w.t)*wOf Y T+small d w.s w.r at c
    rw [c,coeff_add,coeff_add,coeff_C_mul,b,mul_zero,add_zero,
      coeff_eq_zero_above (small_bound _ _ _) (by omega),add_zero]
  refine ⟨?_,l,?_⟩
  · intro i hi
    change vOf Y D=vOf Y T-C (2*w.t) at a
    rw [a,coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero]
  have hl : (lOf Y D).coeff 7=0 := (l 7 (by decide)).trans ok.L7
  exact degree_drop_of_coeff (Nat.le_of_lt_succ (l_bound hy (freeFactor_center _ _))) hl (by decide)

#print axioms free_difference
#print axioms free_upper_entries
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
