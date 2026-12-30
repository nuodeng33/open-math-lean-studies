import ShoalSplit

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {η : Type} [Fintype η]
  {J : η → Ideal R} {w : η → R}

theorem last_coset (hw : separates J w) {v : Option η → R}
    (hv : v ∈ relations (opposite w) (layers J univ)) :
    v ∈ localRows (relations (opposite w) (layers J univ)) (Fintype.card η)
      ↔ v none ∈ ⨆ i, J i := by
  rw [opposite_space] at hv ⊢
  rw [← common hw]
  exact exact_test hv

theorem best (hw : separates J w) :
    multipliers (relations (opposite w) (layers J univ)) (Fintype.card η) = ⨆ i, J i := by
  rw [opposite_space,← common hw]
  ext a
  constructor
  · intro h
    have hm := h _ (constant_row (relations w (layers J univ)) 1)
    have he : a • row η 1 = row η a := by ext; simp [row]
    rw [he] at hm
    exact (exact_test (constant_row _ _)).mp hm
  · intro ha t ht
    apply (exact_test ((shifted _).smul_mem a ht)).mpr
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    exact (coefficients _).mul_mem_left _ ha

theorem compulsory (hw : separates J w) (hne : (⨆ i, J i) ≠ ⊤) :
    row η 1 ∈ relations (opposite w) (layers J univ) ∧
    row η 1 ∉ localRows (relations (opposite w) (layers J univ)) (Fintype.card η) := by
  have ht : row η 1 ∈ relations (opposite w) (layers J univ) := by
    rw [opposite_space]
    exact constant_row _ _
  exact ⟨ht,fun hm => hne ((Ideal.eq_top_iff_one _).mpr ((last_coset hw ht).mp hm))⟩

theorem universal (h : ∀ M : Ideal R, M.IsMaximal → ∀ i, branch M (J i))
    (hw : separates J w) (a : R) :
    (∀ (ι : Type) [Fintype ι] (z : ι → R), a ∈
      multipliers (relations z (layers J univ)) (Fintype.card η)) ↔ a ∈ ⨆ i, J i := by
  constructor
  · intro ha
    rw [← best hw]
    exact ha _ (opposite w)
  · intro ha ι _ z
    exact all_kill h z ha

theorem sharp (h : ∀ M : Ideal R, M.IsMaximal → ∀ i, branch M (J i))
    (hw : separates J w) (hne : (⨆ i, J i) ≠ ⊤) :
    (∀ (ι : Type) [Fintype ι] (z : ι → R),
      localRows (relations z (layers J univ)) (Fintype.card η+1) =
        relations z (layers J univ)) ∧
    (row η 1 ∈ relations (opposite w) (layers J univ) ∧
     row η 1 ∉ localRows (relations (opposite w) (layers J univ)) (Fintype.card η)) ∧
    (∀ a : R, (∀ (ι : Type) [Fintype ι] (z : ι → R),
      a ∈ multipliers (relations z (layers J univ)) (Fintype.card η)) ↔ a ∈ ⨆ i, J i) :=
  ⟨fun _ _ z => all_arity h z,compulsory hw hne,universal h hw⟩

end
end LocalArity
