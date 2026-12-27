import FirstPoleRise

/-! Read the odd slots of the original, unscaled division in descending
order. At the last possible pivot V has no coefficient left. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2050000
set_option maxRecDepth 22000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {u : Γ}

theorem early_nine (hu : 0 < u) (three : v 3=1)
    (T V W L P O Y : K[X]) (hT : T=L+V*W) (hY : O+T*P+T*T*V=Y)
    (t0 : T.coeff 0=1) (v0 : V.coeff 0=1) (w0 : W.coeff 0=1)
    (ht : (parityGrade v u).Good T) (hv : (parityGrade v u).Good V)
    (hw : (parityGrade v u).Good W) (hp : (parityGrade v u).Good P)
    (hy : early v u 10 Y) (ho : ∀ j, j < 10 → O.coeff j=0)
    (ew : early v u 10 W) (lp : ∀ j, j < 10 → j%2=1 → v (L.coeff j-P.coeff j)<u)
    (p0 : ∀ j, j < 9 → P.coeff j=0) (v9 : V.coeff 9=0) :
    ∀ k, k < 10 → k%2=1 →
      v (T.coeff k)<u ∧ v (V.coeff k)<u ∧ v (P.coeff k)<u := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hk'
    have ht' : early v u k T := fun i hi hi' => (ih i hi (by omega) hi').1
    have hv' : early v u k V := fun i hi hi' => (ih i hi (by omega) hi').2.1
    have hw' : early v u k W := fun i hi hi' => ew i (by omega) hi'
    have hp' : early v u k P := fun i hi hi' => (ih i hi (by omega) hi').2.2
    have endp : V.coeff k=0 ∨ P.coeff k=0 := by
      by_cases h : k=9
      · exact Or.inl (h.symm ▸ v9)
      exact Or.inr (p0 _ (by omega))
    exact first_odd_step hu three hk' T V W L P O Y hT hY t0 v0 w0 (p0 0 (by decide))
      ht hv hw hp ht' hv' hw' hp' (hy k hk hk') (ho k hk) (ew k hk hk') (lp k hk hk') endp

theorem reverse_nine (hu : 0 < u) (three : v 3=1)
    (T V W L P O Y : K[X]) (hT : T=L+V*W) (hY : O+T*P+T*T*V=Y)
    (t0 : Centered T 12) (v0 : Centered V 8) (w0 : Centered W 4)
    (hL : L.natDegree ≤ 6) (hP : P.natDegree ≤ 11) (hO : O.natDegree ≤ 11)
    (ht : (parityGrade v u).Good T) (hv : (parityGrade v u).Good V)
    (hw : (parityGrade v u).Good W) (hp : (parityGrade v u).Good P)
    (hy : ∀ j, j%2=1 → v (Y.coeff j)<u)
    (lw : v (W.coeff 1)<u) (lg : v (L.coeff 5)<u)
    (lp : v (L.coeff 3-P.coeff 11)<u) :
    v (T.coeff 9)<u ∧ v (P.coeff 11)<u := by
  have tr : reflect 12 T = reflect 12 L + reflect 8 V * reflect 4 W := by
    rw [hT,reflect_add,←reflect_mul V W v0.degree.le w0.degree.le]
  have yr : reflect 32 O + reflect 12 T * reflect 20 P +
      reflect 12 T * reflect 12 T * reflect 8 V = reflect 32 Y := by
    have p : P.natDegree ≤ 20 := by omega
    rw [←reflect_mul T T t0.degree.le t0.degree.le,
      ←reflect_mul (T*T) V (t0.mul t0).degree.le v0.degree.le,
      ←reflect_mul T P t0.degree.le p,←hY,reflect_add,reflect_add]
  have ev : (reflect 8 V).coeff 9 = 0 := by
    rw [coeff_reflect,revAt_eq_self_of_lt (by decide)]
    exact coeff_eq_zero_above v0.degree.le (by decide)
  have ep (j : ℕ) (hj : j < 9) : (reflect 20 P).coeff j=0 := by
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_above hP (by omega)
  have eo (j : ℕ) (hj : j < 10) : (reflect 32 O).coeff j=0 := by
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_above hO (by omega)
  have ey : early v u 10 (reflect 32 Y) := by
    intro j hj oj
    rw [coeff_reflect,revAt_le (by omega)]
    exact hy _ (by omega)
  have ew : early v u 10 (reflect 4 W) := by
    intro j hj oj
    rw [coeff_reflect]
    by_cases h : 4 < j
    · rw [revAt_eq_self_of_lt h,coeff_eq_zero_above w0.degree.le h,map_zero]
      exact hu
    rcases (show j=1 ∨ j=3 by omega) with rfl|rfl
    · rw [revAt_le (by decide),w0.prev (by decide),map_zero]
      exact hu
    exact lw
  have eL (j) (hj : j < 10) (oj : j%2=1) :
      v ((reflect 12 L).coeff j-(reflect 20 P).coeff j)<u := by
    by_cases h : j=9
    · subst j
      rw [coeff_reflect,coeff_reflect,revAt_le (by decide),revAt_le (by decide)]
      exact lp
    rw [ep _ (by omega),sub_zero,coeff_reflect,revAt_le (by omega)]
    by_cases g : j=7
    · subst j
      exact lg
    rw [coeff_eq_zero_above hL (by omega),map_zero]
    exact hu
  have t : (reflect 12 T).coeff 0=1 := by rw [coeff_reflect,revAt_zero,t0.top]
  have vv : (reflect 8 V).coeff 0=1 := by rw [coeff_reflect,revAt_zero,v0.top]
  have ww : (reflect 4 W).coeff 0=1 := by rw [coeff_reflect,revAt_zero,w0.top]
  have res := early_nine hu three _ _ _ _ _ _ _ tr yr t vv ww
    (reflect_good ht 12 (by decide)) (reflect_good hv 8 (by decide))
    (reflect_good hw 4 (by decide)) (reflect_good hp 20 (by decide))
    ey eo ew eL ep ev
  have a := (res 3 (by decide) (by decide)).1
  have b := (res 9 (by decide) (by decide)).2.2
  rw [coeff_reflect,revAt_le (by decide)] at a b
  exact ⟨a,b⟩

#print axioms early_nine
#print axioms reverse_nine
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
