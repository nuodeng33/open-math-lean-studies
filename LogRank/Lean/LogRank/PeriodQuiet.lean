module

public import LogRank.PeriodContrast

/-! A sparse basis of contrasts allows a simultaneous row restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {h c m L : ℕ} {f : X → Y → Bool} {A S T : Finset X} {B V : Finset Y}
variable {y z : Y} {b : Bool}

theorem sparse_union {I : Type} [Fintype I] (E : I → Finset X)
    (hr : Fintype.card I ≤ h) (he : ∀ i, 2*h*(E i).card ≤ A.card) :
    2 * (univ.biUnion E).card ≤ A.card := by
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr hne =>
    have hp := Fintype.card_pos (α := I)
    have hh : 0 < h := hp.trans_le hr
    apply Nat.le_of_mul_le_mul_left _ hh
    calc
      _ = (2*h) * (univ.biUnion E).card := by ring
      _ ≤ (2*h) * ∑ i, (E i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _ : I, A.card := by rw [Finset.mul_sum]; exact sum_le_sum fun i _ => he i
      _ ≤ h*A.card := by
        rw [sum_const,card_univ,smul_eq_mul]
        exact Nat.mul_le_mul_right _ hr

theorem quiet (hy : y ∈ B) (hz : V ⊆ B)
    (he : ∀ z ∈ V, 2 * size f A B * (side f A y z b).card ≤ A.card) :
    ∃ T ⊆ A, A.card ≤ 2*T.card ∧ ∀ x ∈ T, ∀ z ∈ V, (f x y ^^ f x z) ≠ b := by
  let M := Matrix.of (fun x : A => fun z : V => contrast f A y z b x)
  obtain ⟨a,_,ha⟩ := code_columns M
  let E := fun i => side f A y (a i) b
  let R := univ.biUnion E
  have hr : 2 * R.card ≤ A.card :=
    sparse_union E (by rw [Fintype.card_fin]; exact contrast_rank _ _ hy hz _)
      (fun i => he _ (a i).property)
  refine ⟨A \ R,sdiff_subset,?_,?_⟩
  · have hu : A ⊆ (A \ R) ∪ R := by intro x hx; simp [hx]
    have ht := (card_le_card hu).trans (card_union_le _ _)
    omega
  intro x hx z hz'
  obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
  let l := LinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) (⟨x,hx'⟩ : A)
  have hs : Submodule.span ℝ (Set.range M.col) ≤ l.ker := by
    rw [← ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (contrast_zero f A y (a i) b ⟨x,hx'⟩).mpr
    exact fun hh => hn (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx',hh⟩⟩)
  exact (contrast_zero f A y z b ⟨x,hx'⟩).mp (LinearMap.mem_ker.mp
    (hs (Submodule.subset_span (Set.mem_range_self (⟨z,hz'⟩ : V)))))

end LogRank.Periods
