module

public import PolygonXC.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# A coordinate basis for a subspace

Take a smallest set of coordinates detecting every nonzero vector. Each of its coordinates
admits a pivot vector, and these vectors give a basis whose pivot entries are fixed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Lower

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The entries of these basis vectors on the pivot coordinates form the identity matrix.
Only the entries at complementary coordinates are needed to describe the subspace. -/
lemma coordinate_basis (S : Submodule ℝ (G → ℝ)) :
    ∃ (s : Finset G) (b : s → G → ℝ), (∀ j, b j ∈ S) ∧
      (∀ j i : s, b j i = if i = j then 1 else 0) ∧
      ∀ v ∈ S, v = ∑ j : s, v j • b j := by
  classical
  let detects := fun s : Finset G ↦ ∀ v ∈ S, (∀ j ∈ s, v j = 0) → v = 0
  let A := Finset.univ.powerset.filter detects
  have hA (s : Finset G) : s ∈ A ↔ detects s := by
    simp [A]
  have hu : Finset.univ ∈ A := (hA _).mpr (fun _ _ h ↦ funext (fun j ↦ h j (Finset.mem_univ _)))
  obtain ⟨s, hs, hmin⟩ := A.exists_min_image Finset.card ⟨_, hu⟩
  have hdet := (hA _).mp hs
  have hpiv (j : s) : ∃ v ∈ S, ∀ i : s, v i = if i = j then 1 else 0 := by
    have hbad : ¬ detects (s.erase j) :=
      fun h ↦ (Finset.card_erase_lt_of_mem j.property).not_ge (hmin _ ((hA _).mpr h))
    unfold detects at hbad
    push Not at hbad
    obtain ⟨v, hv, hzero, hne⟩ := hbad
    have hj : v j ≠ 0 := by
      intro h
      apply hne
      refine hdet _ hv (fun i hi ↦ ?_)
      by_cases hi' : i = (j : G)
      · rwa [hi']
      · exact hzero i (Finset.mem_erase.mpr ⟨hi', hi⟩)
    refine ⟨(v j)⁻¹ • v, S.smul_mem _ hv, fun i ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · rw [ite_eq_left h, h, inv_mul_cancel₀ hj]
    · rw [ite_eq_right h, hzero i (Finset.mem_erase.mpr
        ⟨fun e ↦ h (Subtype.ext e), i.property⟩), mul_zero]
  choose b hb he using hpiv
  refine ⟨s, b, hb, he, fun v hv ↦ sub_eq_zero.mp (hdet _ (S.sub_mem hv
    (S.sum_mem (fun j _ ↦ S.smul_mem _ (hb j)))) (fun i hi ↦ ?_))⟩
  let k : s := ⟨i, hi⟩
  change v k - (∑ j : s, v j • b j) k = 0
  simp [Finset.sum_apply, he, mul_ite]

end PolygonXC.Lower
