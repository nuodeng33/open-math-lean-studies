import FirstPoleRed
import BReflection.AdicPriority

/-! Integral coordinates at an arbitrary extension of the auxiliary place. Only the overflowing affine coordinates acquire denominators. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000


open IsLocalRing
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (V : Valuation E Γ)

abbrev ground (z : E) : ResidueField V.valuationSubring :=
  GeometricMass.Tail.red V.valuationSubring z

theorem ground_lift (z : V.valuationSubring) :
    ground V (z:E)=residue V.valuationSubring z := GeometricMass.Tail.red_of z

theorem ground_one : ground V 1=1 := GeometricMass.Tail.red_one _
theorem ground_zero : ground V 0=0 := GeometricMass.Tail.red_zero _

theorem ground_small {z : E} (h : V z<1) : ground V z=0 := by
  let a : V.valuationSubring := ⟨z,h.le⟩
  exact (ground_lift V a).trans ((residue_eq_zero_iff a).mpr
    ((Valuation.mem_maximalIdeal_iff E V).mpr h))

theorem ground_ne {z : E} (h : V z=1) : ground V z≠0 := by
  let a : V.valuationSubring := ⟨z,h.le⟩
  intro hz
  have q := (residue_eq_zero_iff a).mp ((ground_lift V a).symm.trans hz)
  exact h.not_lt ((Valuation.mem_maximalIdeal_iff E V).mp q)

theorem ground_iff {z : E} (h : V z≤1) : ground V z=0 ↔ V z<1 := by
  refine ⟨?_,ground_small V⟩
  intro hz
  exact lt_of_le_of_ne h (fun t => ground_ne V t hz)

def poleDiv (z : E) : E := if V z≤1 then 1 else z⁻¹
def hasPole (z : E) : Bool := decide (1<V z)

theorem pole_pivot (z : E) : poleDiv V z*z=if hasPole V z then 1 else z := by
  by_cases h : V z≤1
  · simp [poleDiv,hasPole,h,not_lt.mpr h]
  have g : 1<V z := lt_of_not_ge h
  have n : z≠0 := (map_ne_zero V).mp (zero_lt_one.trans g).ne'
  simp [poleDiv,hasPole,h,g,n]

theorem pole_bounds (z : E) :
    V (poleDiv V z)≤1 ∧ V (poleDiv V z*z)≤1 ∧
    ground V (poleDiv V z)=if hasPole V z then 0 else 1 := by
  rw [pole_pivot]
  by_cases h : V z≤1
  · simp [poleDiv,hasPole,h,not_lt.mpr h,ground_one]
  have g : 1<V z := lt_of_not_ge h
  have s : V (poleDiv V z)<1 := by
    rw [poleDiv,ite_eq_right h,map_inv₀]
    exact inv_lt_one_of_one_lt₀ g
  refine ⟨s.le,?_,?_⟩
  · simp [hasPole,g]
  rw [ground_small V s]
  simp [hasPole,g]

theorem max_group (x : Fin 11 → E) (I : Fin 3 → Fin 11)
    (ne : x (I 0)≠0) :
    ∃ i : Fin 3, x (I i)≠0 ∧
    (∀ j,V (x (I j))≤V (x (I i))) ∧
    (∀ j,V (x (I j)/x (I i))≤1) ∧
    (∀ j, j < i → V (x (I j)/x (I i))<1) := by
  obtain ⟨d,hd,hmax,hfirst⟩ := positive_weight_max_first (fun _ : Fin 3=>1)
    (by simp) (fun i=>V (x (I i))) ⟨0,(map_ne_zero V).mpr ne⟩
  have hval : 0<V (x (I d)) := pos_of_ne_zero hd
  refine ⟨d,(map_ne_zero V).mp hd,?_,?_,?_⟩
  · intro i; simpa only [pow_one] using hmax i
  · intro i; rw [V.map_div,div_le_one₀ hval]; simpa only [pow_one] using hmax i
  · intro i hi; rw [V.map_div,div_lt_one₀ hval]; simpa only [pow_one] using hfirst i hi

#print axioms ground_lift
#print axioms ground_small
#print axioms ground_ne
#print axioms ground_iff
#print axioms pole_pivot
#print axioms pole_bounds
#print axioms max_group
end
end MultiplicationBudget.BReflection.Balanced
