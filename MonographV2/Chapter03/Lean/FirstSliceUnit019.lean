import FirstSlicePair019
import FirstGeometric019

/-! Keep the three extra-equation cases explicit. The remaining
condition has two scalar arguments x and f, both nonzero, in a
single algebraically closed extension. No finite-field point search
is used for that quantifier. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 28000
variable {K : Type} [Field K] [CharP K 31]

theorem extend_five (a : Fin 5 → K) (h : FiveTest a) :
    ∃ z : ℕ → K, equations z ∧ ∀ i : Fin 5, z i.val=a i := by
  let z := fromFive a
  obtain ⟨hx,hd,he,hc⟩ := h
  have hh : High z := (pivot_open z hx hd).mpr ⟨he,fromFive_values a⟩
  have hz : z 6=0 := rfl
  obtain ⟨t,ht⟩ := (eliminated_rows z (z 9) (slope z) 2
    (show weightQ z 2 ≠ 0 from hd)).mpr hc
  refine ⟨line z (z 9) (slope z) t,(eleven_rows _).mpr
    ⟨(high_slice z hz t).mpr hh,(bottom_iff _ _ _ _).mpr ht⟩,?_⟩
  intro i
  fin_cases i <;> rfl

theorem secondary_forces_zero (w : Fin 3 → K) (hh : coeffH (w 0) (w 1)≠0)
    (h : reducedTest (openH w)) :
    ∃ z : ℕ → K, equations z ∧ z 2=0 := by
  have he : E (fromFive (openH w))=0 := by
    rw [first_relation]
    change coeffH (w 0) (w 1)*(-restE (w 0) (w 1)/coeffH (w 0) (w 1)) +
      restE (w 0) (w 1) + 11*0*w 2 = 0
    rw [mul_div_cancel₀ _ hh,neg_add_cancel,mul_zero,zero_mul,add_zero]
  obtain ⟨z,hz,e⟩ := extend_five _ ((separate_E _).mpr ⟨he,h⟩)
  exact ⟨z,hz,e 2⟩

theorem exceptional_forces_zero (w : Fin 3 → K) (hx : w 0^2=3)
    (h : reducedTest (cornerH w)) :
    ∃ z : ℕ → K, equations z ∧ z 2=0 := by
  have he : E (fromFive (cornerH w))=0 := by
    rw [first_relation]
    change coeffH (15*w 0+20) (w 0)*w 1 + restE (15*w 0+20) (w 0) + 11*0*w 2 = 0
    rw [(coeff_zero _ _).mpr rfl,(corner_relation _).mpr hx]
    ring
  obtain ⟨z,hz,e⟩ := extend_five _ ((separate_E _).mpr ⟨he,h⟩)
  exact ⟨z,hz,e 2⟩

variable [IsAlgClosed K]

theorem open_primary (hn : ¬∃ z : ℕ → K, equations z ∧ z 2=0) :
    (∃ z : ℕ → K, equations z ∧ z 1≠0 ∧ D z≠0) ↔
      ∃ x f : K, f≠0 ∧ x≠0 ∧ ¬OverD.allExcluded x f := by
  rw [open_equivalence,test_four,FourOrFewer,primary_criterion,OverD.primary_pair]
  apply or_iff_left
  rintro (⟨w,hh,h⟩|⟨w,hx,h⟩)
  · exact hn (secondary_forces_zero w hh h)
  · exact hn (exceptional_forces_zero w hx h)

theorem unit_pairs (F : Type) [Field F] [CharP F 31] [IsAlgClosed F] [Algebra (ZMod 31) F] :
    (1 : Poly) ∈ ideal ↔
      (¬∃ z : ℕ → F, equations z ∧ z 1=0) ∧
      (¬∃ z : ℕ → F, equations z ∧ D z=0) ∧
      (¬∃ z : ℕ → F, equations z ∧ z 2=0) ∧
      (∀ x f : F, x≠0 → f≠0 → OverD.allExcluded x f) := by
  have hu : (1 : Poly) ∈ ideal ↔ ¬∃ z : ℕ → F, equations z :=
    Reduction.geometric_unit F 31 10 2502 orig
  rw [hu]
  constructor
  · intro h
    have aux (q : (ℕ → F) → Prop) : ¬∃ z : ℕ → F, equations z ∧ q z := by
      rintro ⟨z,hz,_⟩
      exact h ⟨z,hz⟩
    refine ⟨aux _,aux _,aux _,?_⟩
    intro x f hx hf
    by_contra he
    obtain ⟨z,hz,_⟩ := (open_primary (K:=F) (aux _)).mpr ⟨x,f,hf,hx,he⟩
    exact h ⟨z,hz⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩ ⟨z,hz⟩
    have hx : z 1≠0 := fun h => h₁ ⟨z,hz,h⟩
    have hd : D z≠0 := fun h => h₂ ⟨z,hz,h⟩
    obtain ⟨x,f,hf,hx',he⟩ := (open_primary h₃).mp ⟨z,hz,hx,hd⟩
    exact he (h₄ x f hx' hf)

#print axioms extend_five
#print axioms secondary_forces_zero
#print axioms exceptional_forces_zero
#print axioms open_primary
#print axioms unit_pairs
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
