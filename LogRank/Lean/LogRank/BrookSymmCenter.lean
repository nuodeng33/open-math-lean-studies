module

public import LogRank.ArcBase

/-! The orthogonal average over each nonempty word's permutation class. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

def orbit (a : Key Z d) : Finset (Key Z d) :=
  univ.filter fun b => a.val.Perm b.val

def center (Z : Type) [Fintype Z] (d : ℕ) : Op Z d :=
  Matrix.of fun a b => if a = empty Z d then 0 else
    if a.val.Perm b.val then ((orbit a).card : ℝ)⁻¹ else 0

theorem mem_orbit (a b : Key Z d) : b ∈ orbit a ↔ a.val.Perm b.val := by
  simp only [orbit,mem_filter,mem_univ,true_and]

theorem orbit_pos (a : Key Z d) : 0 < ((orbit a).card : ℝ) := by
  exact_mod_cast card_pos.mpr ⟨a,(mem_orbit _ _).mpr (List.Perm.refl _)⟩

theorem orbit_eq {a b : Key Z d} (h : a.val.Perm b.val) :
    orbit a = orbit b := by
  ext z
  rw [mem_orbit,mem_orbit]
  exact ⟨fun e => h.symm.trans e,fun e => h.trans e⟩

omit [Fintype Z] in
theorem perm_empty {a b : Key Z d} (h : a.val.Perm b.val) :
    a = empty Z d ↔ b = empty Z d := by
  rw [Subtype.ext_iff,Subtype.ext_iff]
  change a.val = [] ↔ b.val = []
  rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,h.length_eq]

theorem center_symm : (center Z d)ᵀ = center Z d := by
  ext a b
  simp only [center,transpose_apply,of_apply]
  by_cases h : a.val.Perm b.val
  · simp only [perm_empty h,ite_eq_left h,ite_eq_left h.symm,orbit_eq h]
  · have h' : ¬ b.val.Perm a.val := fun e => h e.symm
    simp [h,h']

theorem center_row (a : Key Z d) (x : Coef Z d) :
    (center Z d *ᵥ x) a = if a = empty Z d then 0 else
      ((orbit a).card : ℝ)⁻¹ * ∑ b ∈ orbit a, x b := by
  by_cases h : a = empty Z d
  · simp [mulVec,dotProduct,center,h]
  simp only [mulVec,dotProduct,center,of_apply,h,ite_false,ite_mul,zero_mul,
    ← sum_filter,← mul_sum]
  rfl

theorem center_empty (x : Coef Z d) : (center Z d *ᵥ x) (empty Z d) = 0 := by
  rw [center_row,ite_eq_left rfl]

theorem center_central (x : Coef Z d) : central (center Z d *ᵥ x) := by
  intro a b h
  simp only [center_row,perm_empty h,orbit_eq h]

theorem center_fixed (hv : central v) : center Z d *ᵥ v = clean v := by
  funext a
  rw [center_row]
  by_cases h : a = empty Z d
  · rw [ite_eq_left h,h,clean_nil]
  rw [ite_eq_right h,clean,present,ite_eq_right h,one_mul]
  have he : (∑ b ∈ orbit a, v b) = ∑ _b ∈ orbit a, v a :=
    sum_congr rfl fun b hb => (hv a b ((mem_orbit _ _).mp hb)).symm
  rw [he,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ (orbit_pos a).ne']

theorem center_sq : center Z d * center Z d = center Z d := by
  apply mulVec_injective
  funext x
  rw [← mulVec_mulVec,center_fixed (center_central x),clean_of (center_empty x)]

theorem center_short : Moment.Contractive (center Z d) := by
  have hn (i j : Key Z d) : 0 ≤ center Z d i j := by
    simp only [center,of_apply]
    split_ifs <;> positivity
  have hr (i : Key Z d) : (∑ j, center Z d i j) ≤ 1 := by
    by_cases h : i = empty Z d
    · simp [center,h]
    simp only [center,of_apply,h,ite_false,← sum_filter,sum_const,nsmul_eq_mul]
    change ((orbit i).card : ℝ) * ((orbit i).card : ℝ)⁻¹ ≤ 1
    rw [mul_inv_cancel₀ (orbit_pos i).ne']
  have hc (j : Key Z d) : (∑ i, center Z d i j) ≤ 1 := by
    have h := hr j
    rw [← center_symm] at h
    exact h
  intro x
  simpa only [one_mul] using schur_test hn hr hc zero_le_one x

theorem center_left (hv : central v) (h₀ : v (empty Z d) = 0) (x : Coef Z d) :
    v ⬝ᵥ (center Z d *ᵥ x) = v ⬝ᵥ x := by
  rw [adjoint,center_symm,center_fixed hv,clean_of h₀]

end LogRank.Square.Fast.Brook
