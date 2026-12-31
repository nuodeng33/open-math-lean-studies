import DivisorCoverCount

noncomputable section
namespace DivisorCover
open Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {I : Type*}

/-- Include the given old terms. A row may use old terms and labels in strictly
smaller height, with arbitrary coefficients on all the errors. -/
def triangular (K : Type*) [Field K] [Module K V]
    (m : Submodule K V) (height : I → ℕ) (c : I → K) (x y : I → V) : Prop :=
  ∀ i, y i - c i • x i ∈ m ⊔ span K (x '' {j | height j < height i})

variable {m : Submodule K V} {height : I → ℕ} {c : I → K} {x y : I → V}

theorem contain (h : triangular K m height c x y)
    {D : Submodule K V} (hm : m ≤ D) (hx : ∀ j, x j ∈ D) (i : I) : y i ∈ D := by
  have hle : m ⊔ span K (x '' {j | height j < height i}) ≤ D := by
    refine sup_le hm (Submodule.span_le.mpr ?_)
    rintro z ⟨j,_,rfl⟩
    exact hx j
  have hw := D.add_mem (hle (h i)) (D.smul_mem (c i) (hx i))
  rwa [sub_add_cancel] at hw

theorem recover (h : triangular K m height c x y) (hn : ∀ i, c i ≠ 0)
    {D : Submodule K V} (hm : m ≤ D) (hy : ∀ i, y i ∈ D) (i : I) : x i ∈ D := by
  suffices ∀ n : ℕ, ∀ i, height i = n → x i ∈ D from this (height i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro i rfl
    have hle : m ⊔ span K (x '' {j | height j < height i}) ≤ D := by
      refine sup_le hm (Submodule.span_le.mpr ?_)
      rintro _ ⟨j,hj,rfl⟩
      exact ih (height j) hj j rfl
    have hw := D.sub_mem (hy i) (hle (h i))
    rw [sub_sub_cancel] at hw
    exact (D.smul_mem_iff (hn i)).mp hw

theorem same_span (h : triangular K m height c x y) (hn : ∀ i, c i ≠ 0) :
    m ⊔ span K (Set.range y) = m ⊔ span K (Set.range x) := by
  apply le_antisymm
  · refine sup_le le_sup_left (span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact contain h le_sup_left
      (fun j => (le_sup_right (a:=m) (b:=span K (Set.range x))) (subset_span ⟨j,rfl⟩)) i
  · refine sup_le le_sup_left (span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact recover h hn le_sup_left
      (fun j => (le_sup_right (a:=m) (b:=span K (Set.range y))) (subset_span ⟨j,rfl⟩)) i

end DivisorCover
