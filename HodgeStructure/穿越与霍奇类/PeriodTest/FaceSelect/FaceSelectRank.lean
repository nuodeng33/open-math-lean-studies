import FaceSelectActive

/-! The active equalities can be replaced by independent original rows. -/

namespace FaceSelect

variable {I D V : Type*} [Fintype I] [AddCommMonoid D]
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

theorem adequate_basis (w : I → V) (t : Finset I) :
    ∃ s : Finset I, s ⊆ t ∧ s.card ≤ Module.finrank ℚ V ∧
      LinearIndepOn ℚ w (s : Set I) ∧ ∀ f : V →ₗ[ℚ] ℚ,
        (∀ i ∈ s, f (w i) = 0) → ∀ i ∈ t, f (w i) = 0 := by
  classical
  obtain ⟨A, ha, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ w) (Set.empty_subset (t : Set I))
  refine ⟨A.toFinset, fun i h => ha (Set.mem_toFinset.mp h), ?_, ?_, ?_⟩
  · rw [Set.toFinset_card]
    exact LinearIndependent.fintype_card_le_finrank hi
  · simpa using hi
  · intro f hf i hit
    have hk : Submodule.span ℚ (w '' A) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      exact LinearMap.mem_ker.mpr (hf u (Set.mem_toFinset.mpr hu))
    exact LinearMap.mem_ker.mp (hk (hs ⟨i, hit, rfl⟩))

theorem active_basis {M : Set D} {L : I → D →+ ℤ} {Z : Set I}
    (hm : Closed M) (h : ∃ d ∈ M, Feasible L Z d)
    (w : I → V) (f : D → V →ₗ[ℚ] ℚ)
    (hfac : ∀ d i, f d (w i) = (L i d : ℚ)) :
    ∃ d ∈ M, Feasible L Z d ∧ ∃ s : Finset I,
      s ⊆ tight L d ∧ s.card ≤ Module.finrank ℚ V ∧
      LinearIndepOn ℚ w (s : Set I) ∧
      ∀ e ∈ M, (∀ i ∈ s, L i e = 0) → Feasible L Z e := by
  obtain ⟨d, hd, hf, hrest⟩ := all_active hm h
  obtain ⟨s, hs, hc, hi, hsp⟩ := adequate_basis w (tight L d)
  refine ⟨d, hd, hf, s, hs, hc, hi, ?_⟩
  intro e he hz
  apply hrest e he
  have h0 (i) (his : i ∈ s) : f e (w i) = 0 := by rw [hfac, hz i his, Int.cast_zero]
  intro i hit
  have hi := hsp (f e) h0 i hit
  rwa [hfac, Int.cast_eq_zero] at hi

variable {J : Type*} [Fintype J]

def weight (A : I → J → ℤ) (u : D →+ (J → ℤ)) (i : I) : D →+ ℤ where
  toFun d := ∑ j, A i j * u d j
  map_zero' := by simp
  map_add' d e := by simp [mul_add, Finset.sum_add_distrib]

def row (A : I → J → ℤ) (i : I) : J → ℚ := fun j => A i j

def pair (u : D →+ (J → ℤ)) (d : D) : (J → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ j, v j * (u d j : ℚ)
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_assoc]

omit [Fintype I] in
theorem factor (A : I → J → ℤ) (u : D →+ (J → ℤ)) (d : D) (i : I) :
    pair u d (row A i) = (weight A u i d : ℚ) := by
  change ∑ j, (A i j : ℚ) * (u d j : ℚ) = ((∑ j, A i j * u d j : ℤ) : ℚ)
  simp

theorem compress {M : Set D} {A : I → J → ℤ} {u : D →+ (J → ℤ)} {Z : Set I}
    (hm : Closed M) (h : ∃ d ∈ M, Feasible (weight A u) Z d) :
    ∃ d ∈ M, Feasible (weight A u) Z d ∧ ∃ s : Finset I,
      s ⊆ tight (weight A u) d ∧ s.card ≤ Fintype.card J ∧
      LinearIndepOn ℚ (row A) (s : Set I) ∧
      ∀ e ∈ M, (∀ i ∈ s, weight A u i e = 0) → Feasible (weight A u) Z e := by
  simpa only [Module.finrank_pi] using active_basis hm h (row A) (pair u) (factor A u)

end FaceSelect
