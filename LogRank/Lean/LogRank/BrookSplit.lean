module

public import LogRank.BrookSplitTensor

/-! The shuffle product intertwines with deconcatenation into two half words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Moment Jet
open scoped Classical

variable {Z : Type} [Fintype Z] {k : ℕ}

theorem mix_join (u v : Key Z (k+k) → ℝ) (a b : Key Z k) :
    mix u v (joinWord a b) =
      ∑ p : Duo Z k, cut Z k p a * ∑ q : Duo Z k, cut Z k q b *
        (u (joinWord p.1 q.1) * v (joinWord p.2 q.2)) := by
  rw [mix_read]
  change splitSum (a.val ++ b.val) _ = _
  rw [split_append_read]
  have h (x : Key Z (k+k) → ℝ) (i j : Key Z k) :
      peek x (i.val ++ j.val) = x (joinWord i j) :=
    peek_val x (joinWord i j)
  simp only [h]

def split (Z : Type) [Fintype Z] (k : ℕ) : R₁ Z (k+k) →ₐ[ℝ] R₂ Z k where
  toFun x := (coeff₂ Z k).symm fun p => coeff₁ Z (k+k) x (joinWord p.1 p.2)
  map_one' := by
    apply (coeff₂ Z k).injective
    rw [LinearEquiv.apply_symm_apply,coeff₁_one,coeff₂_one]
    funext ⟨i,j⟩
    by_cases hi : i = empty Z k <;> by_cases hj : j = empty Z k <;>
      simp [Jet.one,tens,hi,hj]
  map_zero' := by simp; rfl
  map_add' x y := by
    apply (coeff₂ Z k).injective
    simp only [map_add,LinearEquiv.apply_symm_apply]
    rfl
  map_mul' x y := by
    apply (coeff₂ Z k).injective
    funext ⟨a,b⟩
    rw [coeff₂_mul]
    simp only [LinearEquiv.apply_symm_apply,coeff₁_mul,mix_join]
  commutes' r := by
    apply (coeff₂ Z k).injective
    rw [LinearEquiv.apply_symm_apply]
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,coeff₁_one,coeff₂_one]
    funext ⟨i,j⟩
    by_cases hi : i = empty Z k <;> by_cases hj : j = empty Z k <;>
      simp [Jet.one,tens,hi,hj]

@[simp] theorem coeff₂_split (x : R₁ Z (k+k)) (a b : Key Z k) :
    coeff₂ Z k (split Z k x) (a,b) = coeff₁ Z (k+k) x (joinWord a b) :=
  congrFun ((coeff₂ Z k).apply_symm_apply _) (a,b)

@[simp] theorem constant₂_split (x : R₁ Z (k+k)) :
    constant₂ Z k (split Z k x) = constant₁ Z (k+k) x := by
  simp

@[simp] theorem left_mem_positive₂ {x : R₁ Z (k+k)} :
    left Z k x ∈ positive₂ Z k ↔ x ∈ positive₁ Z (k+k) := by
  simp [Jet.one]

@[simp] theorem right_mem_positive₂ {x : R₁ Z (k+k)} :
    right Z k x ∈ positive₂ Z k ↔ x ∈ positive₁ Z (k+k) := by
  simp [Jet.one]

@[simp] theorem split_mem_positive₂ {x : R₁ Z (k+k)} :
    split Z k x ∈ positive₂ Z k ↔ x ∈ positive₁ Z (k+k) := by
  simp

omit [Fintype Z] in
theorem exists_joinWord (w : Key Z (k+k)) :
    ∃ a b : Key Z k, joinWord a b = w := by
  have hw := w.property
  refine ⟨⟨w.val.take k,by rw [List.length_take]; exact min_le_left _ _⟩,
    ⟨w.val.drop k,by rw [List.length_drop]; omega⟩,Subtype.ext ?_⟩
  exact List.take_append_drop k w.val

theorem split_injective (Z : Type) [Fintype Z] (k : ℕ) :
    Function.Injective (split Z k) := by
  intro x y h
  apply (coeff₁ Z (k+k)).injective
  funext w
  obtain ⟨a,b,rfl⟩ := exists_joinWord w
  rw [← coeff₂_split,← coeff₂_split,h]

end LogRank.Square.Fast.Brook
