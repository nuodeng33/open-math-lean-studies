import FirstPoleGradedPair

/-! The odd component vanishes precisely when the scale can be
lowered. The proof uses the finite degree bound, and requires no
discreteness of the value group. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K} {ω : K}

theorem shadow_zero_of_small {P : K[X]} (hn : ω≠0)
    {u} (p : (parityGrade A.valuation u).Good P) (hs : u < A.valuation ω) :
    shadow A ω P 1=0 := by
  ext i
  rw [shadow_coeff,view,coeff_zero]
  exact view_vanish hn (((p _).2 (by omega)).trans_lt hs) (by omega)

theorem smaller_when_zero {P : K[X]} {a : K} (hn : ω≠0)
    (ha : A.valuation a < A.valuation ω)
    (p : (parityGrade A.valuation (A.valuation ω)).Good P)
    (hz : shadow A ω P 1=0) :
    ∃ u, A.valuation a ≤ u ∧ u < A.valuation ω ∧ (parityGrade A.valuation u).Good P := by
  have tiny (i : ℕ) (hi : i%2=1) : A.valuation (P.coeff i)<A.valuation ω := by
    have t := congrArg (fun R : (ResidueField A)[X] => R.coeff (i/2)) hz
    change (shadow A ω P 1).coeff (i/2)=(0 : (ResidueField A)[X]).coeff (i/2) at t
    rw [shadow_coeff,show 2*(i/2)+1=i by omega,view,layer_odd _ _ hi,coeff_zero] at t
    have h := rescale_le hn (p i)
    rw [hi,pow_one] at h
    have z := (red_vanish h).mp t
    rwa [map_div₀,div_lt_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn))] at z
  have step (n : ℕ) : ∃ u, A.valuation a ≤ u ∧ u < A.valuation ω ∧
      ∀ i : ℕ, i<n → i%2=1 → A.valuation (P.coeff i)≤u := by
    induction n with
    | zero => exact ⟨_,le_rfl,ha,by intro i h;omega⟩
    | succ n ih =>
      obtain ⟨u,hu,hs,b⟩ := ih
      by_cases e : n%2=1
      · refine ⟨max u (A.valuation (P.coeff n)),hu.trans (le_max_left _ _),
          max_lt hs (tiny n e),?_⟩
        intro i h hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|rfl
        · exact (b i h hi).trans (le_max_left _ _)
        exact le_max_right _ _
      exact ⟨u,hu,hs,fun i h hi => b i (by omega) hi⟩
  obtain ⟨u,h,s,b⟩ := step (P.natDegree+1)
  refine ⟨u,h,s,fun i => ⟨(p i).1,?_⟩⟩
  intro hi
  by_cases t : i<P.natDegree+1
  · exact b i t hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),map_zero]
  exact zero_le

theorem shadow_degree {n b : ℕ} {P : K[X]} (h : P.natDegree < 2*(n+1)+b) :
    (shadow A ω P b).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [shadow_coeff,view,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<2*i+b),
    layer_zero]

theorem shadow_center {n : ℕ} {P : K[X]} (h : Centered P (2*n)) (hn : 0<n) :
    (shadow A ω P 0).Monic ∧ (shadow A ω P 0).natDegree=n ∧
    (shadow A ω P 1).natDegree≤n-2 := by
  have le : (shadow A ω P 0).natDegree≤n := shadow_degree (by rw [h.degree];omega)
  have top : (shadow A ω P 0).coeff n=1 := by
    rw [shadow_coeff,add_zero,view,h.top,layer_even _ _ (by omega),red_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ le top,
    natDegree_eq_of_le_of_coeff_ne_zero le (by rw [top]; exact one_ne_zero),?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have z : P.coeff (2*i+1)=0 := by
    by_cases a : 2*i+1+1=2*n
    · rw [show 2*i+1=2*n-1 by omega]
      exact h.prev (by omega)
    exact coeff_eq_zero_of_natDegree_lt (by rw [h.degree];omega)
  rw [shadow_coeff,view,z,layer_zero]

#print axioms smaller_when_zero
#print axioms shadow_degree
#print axioms shadow_center
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
