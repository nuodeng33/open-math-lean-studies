import Mathlib.RingTheory.Nakayama
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Tactic.Abel

open scoped Pointwise

namespace IntegralLoops

variable {A : Type} [AddCommGroup A]

/-- The integral image is the entire group once every reduction is onto. -/
theorem fromAllResidues [Module.Finite ℤ A] (H : AddSubgroup A)
    (h : ∀ n : ℕ, n ≠ 0 → ∀ x : A, ∃ y, x - n • y ∈ H) : H = ⊤ := by
  let U : Submodule ℤ A := AddSubgroup.toIntSubmodule H
  let I : Ideal ℤ := Ideal.span {2}
  have hu : (⊤ : Submodule ℤ A) ≤ U ⊔ I • (⊤ : Submodule ℤ A) := by
    intro x _
    obtain ⟨y,hy⟩ := h 2 (by decide) x
    refine Submodule.mem_sup.mpr ⟨x - (2 : ℕ) • y, hy, (2 : ℕ) • y, ?_, sub_add_cancel _ _⟩
    rw [← natCast_zsmul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (by norm_num)) Submodule.mem_top
  obtain ⟨r,hr,hrU⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top : (⊤ : Submodule ℤ A).FG) le_rfl hu
  have hn : r ≠ 0 := by
    have hd : (2 : ℤ) ∣ r-1 := Ideal.mem_span_singleton.mp hr
    omega
  apply top_unique
  intro x _
  obtain ⟨y,hy⟩ := h r.natAbs (Int.natAbs_ne_zero.mpr hn) x
  have hz : r • y ∈ H :=
    hrU (Submodule.smul_mem_pointwise_smul y r (⊤ : Submodule ℤ A) Submodule.mem_top)
  have hw : r.natAbs • y ∈ H := by
    rcases Int.natAbs_eq r with he | he
    · rw [he, natCast_zsmul] at hz
      exact hz
    · rw [he, neg_zsmul, natCast_zsmul] at hz
      exact H.neg_mem_iff.mp hz
  simpa using H.add_mem hy hw

variable {Γ : Type} [Group Γ]

/-- The cocycle acts by translations on the integral linear kernel.
    No separate linear action away from that kernel is required here. -/
structure Data (Γ A : Type) [Group Γ] [AddCommGroup A] where
  ker : Subgroup Γ
  normal : ker.Normal
  atLevel : ℕ → Subgroup Γ
  b : Γ → A
  translate : ∀ k, k ∈ ker → ∀ g, b (k*g) = b k + b g
  kernelFiniteQuotient : ∀ H : Subgroup Γ, H.FiniteIndex → ker ≤ H →
    ∀ n : ℕ, n ≠ 0 → ∃ m, m ≠ 0 ∧ n ∣ m ∧ atLevel m ≤ H
  finiteAction : ∀ n : ℕ, n ≠ 0 → ∃ S : Subgroup Γ,
    S.FiniteIndex ∧ ∀ g, g ∈ S → ∃ y, b g = n • y
  allFinite : ∀ m : ℕ, m ≠ 0 → ∀ x : A,
    ∃ g, g ∈ atLevel m ∧ ∃ z, x - b g = m • z

variable (D : Data Γ A)

theorem bOne : D.b 1 = 0 := by
  have h := D.translate 1 D.ker.one_mem 1
  simpa using h

def image : AddSubgroup A where
  carrier := {x | ∃ g, g ∈ D.ker ∧ D.b g = x}
  zero_mem' := ⟨1, D.ker.one_mem, bOne D⟩
  add_mem' := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨g*k, D.ker.mul_mem hg hk, D.translate g hg k⟩
  neg_mem' := by
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨g⁻¹, D.ker.inv_mem hg, ?_⟩
    have h := D.translate g hg g⁻¹
    rw [mul_inv_cancel, bOne] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)

theorem residues (n : ℕ) (hn : n ≠ 0) (x : A) :
    ∃ y, x - n • y ∈ image D := by
  let _ : D.ker.Normal := D.normal
  obtain ⟨S,hS,hs⟩ := D.finiteAction n hn
  let _ : S.FiniteIndex := hS
  have hT : (D.ker ⊔ S).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  obtain ⟨m,hm,⟨a,ha⟩,ht⟩ := D.kernelFiniteQuotient (D.ker ⊔ S) hT le_sup_left n hn
  obtain ⟨g,hg,z,hz⟩ := D.allFinite m hm x
  obtain ⟨k,hk,s,hss,hks⟩ := Subgroup.mem_sup_of_normal_left.mp (ht hg)
  obtain ⟨w,hw⟩ := hs s hss
  refine ⟨a • z+w, k,hk,?_⟩
  rw [← hks, D.translate k hk, hw, ha, mul_smul] at hz
  rw [smul_add]
  have hx := sub_eq_iff_eq_add.mp hz
  rw [hx]
  abel

theorem integral [Module.Finite ℤ A] :
    ∀ x : A, ∃ g, g ∈ D.ker ∧ D.b g = x := by
  have hi := fromAllResidues (image D) (residues D)
  intro x
  change x ∈ image D
  rw [hi]
  exact AddSubgroup.mem_top x

end IntegralLoops
