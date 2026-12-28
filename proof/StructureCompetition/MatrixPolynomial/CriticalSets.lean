module

public import StructureCompetition.MatrixPolynomial.CoefficientBands

/-! Candidate tolerances from the actual polynomial in MATRIX-POLYNOMIAL §5.
There are only finitely many finite endpoints. Every one of them is a
critical value, and each critical value occurs at an endpoint. -/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

/-- Zero and half the separations of finite scalar range endpoints. -/
noncomputable def criticalHalfGaps (P : OddPosLeadPoly) : Set ℝ :=
  insert 0 (Set.range (fun ij : Fin P.numExtr × Fin P.numExtr =>
    |criticalValues P ij.1 - criticalValues P ij.2| / 2))

/-- For a bounded interval include distances from both test endpoints. -/
noncomputable def criticalTolerances (P : OddPosLeadPoly) (R : ℝ) : Set ℝ :=
  criticalHalfGaps P ∪
    Set.range (fun i => |criticalValues P i - (-R)|) ∪
    Set.range (fun i => |R - criticalValues P i|)

theorem finite_criticalHalfGaps (P : OddPosLeadPoly) : (criticalHalfGaps P).Finite :=
  (Set.finite_range _).insert _

theorem finite_criticalTolerances (P : OddPosLeadPoly) (R : ℝ) :
    (criticalTolerances P R).Finite :=
  ((finite_criticalHalfGaps P).union (Set.finite_range _)).union (Set.finite_range _)

theorem zero_mem_criticalHalfGaps (P : OddPosLeadPoly) : 0 ∈ criticalHalfGaps P :=
  Set.mem_insert _ _

theorem criticalHalfGaps_subset (P : OddPosLeadPoly) (R : ℝ) :
    criticalHalfGaps P ⊆ criticalTolerances P R :=
  fun _ h => Or.inl (Or.inl h)

theorem zero_mem_criticalTolerances (P : OddPosLeadPoly) (R : ℝ) :
    0 ∈ criticalTolerances P R :=
  criticalHalfGaps_subset P R (zero_mem_criticalHalfGaps P)

/-- A scalar endpoint is finite when it is the coercion of a real number. -/
def finiteRangeEndpoints (P : OddPosLeadPoly) : Set ℝ :=
  {a | ∃ b, (P.closedRange b).lo = (a : EReal) ∨ (P.closedRange b).hi = (a : EReal)}

theorem finiteRangeEndpoints_eq (P : OddPosLeadPoly) :
    finiteRangeEndpoints P = Set.range (criticalValues P) := by
  ext x
  constructor
  · rintro ⟨b,h⟩
    unfold OddPosLeadPoly.closedRange at h
    split_ifs at h with h0 h1 hi
    · simp only [EReal.bot_ne_coe, false_or, EReal.coe_eq_coe_iff] at h
      exact ⟨⟨0,h1⟩,h⟩
    · simp at h
    · let i : Fin P.numExtr := ⟨b.val-1,by omega⟩
      let j : Fin P.numExtr := ⟨b.val,hi⟩
      change min (criticalValues P i : EReal) (criticalValues P j : EReal) = x ∨
        max (criticalValues P i : EReal) (criticalValues P j : EReal) = x at h
      rcases le_total (criticalValues P i : EReal) (criticalValues P j : EReal) with he|he
      · rw [min_eq_left he, max_eq_right he] at h
        exact h.elim (fun ha => ⟨i,EReal.coe_eq_coe_iff.mp ha⟩)
          (fun ha => ⟨j,EReal.coe_eq_coe_iff.mp ha⟩)
      · rw [min_eq_right he, max_eq_left he] at h
        exact h.elim (fun ha => ⟨j,EReal.coe_eq_coe_iff.mp ha⟩)
          (fun ha => ⟨i,EReal.coe_eq_coe_iff.mp ha⟩)
    · simp only [EReal.top_ne_coe, or_false, EReal.coe_eq_coe_iff] at h
      exact ⟨⟨P.numExtr-1,by have := b.2; omega⟩,h⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i.castSucc,?_⟩
    unfold OddPosLeadPoly.closedRange
    by_cases h0 : i.val = 0
    · have ha : 0 < P.numExtr := by omega
      rw [dite_eq_left (show i.castSucc.val = 0 from h0), dite_eq_left ha]
      right
      have hi : (⟨0,ha⟩ : Fin P.numExtr) = i := Fin.ext h0.symm
      simp only [hi,criticalValues]
    · rw [dite_eq_right (show i.castSucc.val ≠ 0 from h0),
        dite_eq_left (show i.castSucc.val < P.numExtr from i.2)]
      let j : Fin P.numExtr := ⟨i.val-1,by omega⟩
      change min (criticalValues P j : EReal) (criticalValues P i : EReal) = criticalValues P i ∨
        max (criticalValues P j : EReal) (criticalValues P i : EReal) = criticalValues P i
      exact (le_total _ _).elim (fun h => Or.inr (max_eq_right h)) (fun h => Or.inl (min_eq_right h))

/-- Restriction to positive gaps changes nothing because zero was already included. -/
theorem mem_criticalHalfGaps_iff (P : OddPosLeadPoly) (t : ℝ) :
    t ∈ criticalHalfGaps P ↔ t = 0 ∨
      ∃ a ∈ finiteRangeEndpoints P, ∃ b ∈ finiteRangeEndpoints P, a < b ∧ t = (b-a)/2 := by
  rw [finiteRangeEndpoints_eq]
  constructor
  · rintro (h|⟨⟨i,j⟩,rfl⟩)
    · exact Or.inl h
    dsimp only
    rcases lt_trichotomy (criticalValues P i) (criticalValues P j) with h|h|h
    · exact Or.inr ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,h,by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]⟩
    · exact Or.inl (by rw [h,sub_self,abs_zero,zero_div])
    · exact Or.inr ⟨_,⟨j,rfl⟩,_,⟨i,rfl⟩,h,by rw [abs_of_pos (sub_pos.mpr h)]⟩
  · rintro (rfl|⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,h,rfl⟩)
    · exact zero_mem_criticalHalfGaps _
    · exact Or.inr ⟨(j,i),by dsimp only; rw [abs_of_pos (sub_pos.mpr h)]⟩

theorem mem_criticalTolerances_iff (P : OddPosLeadPoly) (R t : ℝ) :
    t ∈ criticalTolerances P R ↔ t ∈ criticalHalfGaps P ∨
      ∃ a ∈ finiteRangeEndpoints P, t = |a - (-R)| ∨ t = |R - a| := by
  rw [finiteRangeEndpoints_eq]
  constructor
  · rintro ((h|⟨i,rfl⟩)|⟨i,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_,⟨i,rfl⟩,Or.inl rfl⟩
    · exact Or.inr ⟨_,⟨i,rfl⟩,Or.inr rfl⟩
  · rintro (h|⟨_,⟨i,rfl⟩,h|h⟩)
    · exact criticalHalfGaps_subset _ _ h
    · exact Or.inl (Or.inr ⟨i,h.symm⟩)
    · exact Or.inr ⟨i,h.symm⟩

/-- There is always a greatest candidate no larger than the tolerance. -/
theorem exists_critical_floor {C : Set ℝ} (hc : C.Finite) (hz : 0 ∈ C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ t, 0 ≤ t ∧ IsGreatest (C ∩ Set.Iic δ) t := by
  have hm : 0 ∈ C ∩ Set.Iic δ := ⟨hz,hδ⟩
  obtain ⟨t,ht⟩ := (hc.inter_of_left _).isCompact.exists_isGreatest ⟨0,hm⟩
  exact ⟨t,ht.2 hm,ht⟩

end StructureCompetition.MatrixPolynomial
