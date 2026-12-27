module

public import RankCompetition.NR01.GaleFlag

/-!
# Changing one coordinate by a multiple of another
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {S : Finset (Fin 9)} {A B : E ≃ₗ[ℝ] E}

def shear (i j : Fin 9) (h : i ≠ j) (t : ℝ) : E ≃ₗ[ℝ] E where
  toFun x k := if k = i then x k + t*x j else x k
  invFun x k := if k = i then x k - t*x j else x k
  left_inv := by
    intro x
    funext k
    by_cases e : k = i <;> simp [e,h.symm]
  right_inv := by
    intro x
    funext k
    by_cases e : k = i <;> simp [e,h.symm]
  map_add' := by
    intro x y
    funext k
    by_cases e : k = i <;> simp [e]
    ring
  map_smul' := by
    intro c x
    funext k
    by_cases e : k = i <;> simp [e]
    ring

variable {i j : Fin 9} (h : i ≠ j)

theorem shear_same (t : ℝ) (x : E) : shear i j h t x i = x i + t*x j :=
  ite_eq_left rfl

theorem shear_other (t : ℝ) (x : E) {k : Fin 9} (hk : k ≠ i) :
    shear i j h t x k = x k := ite_eq_right hk

theorem shear_pair (t : ℝ) (x y : E) :
    Slice.weight (shear i j h t x) (shear j i h.symm (-t) y) = Slice.weight x y := by
  let v := shear i j h t x
  let w := shear j i h.symm (-t) y
  have part : ∑ k ∈ (univ.erase i).erase j, v k * w k =
      ∑ k ∈ (univ.erase i).erase j, x k * y k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
    simp only [v,w,shear_other h _ _ (mem_erase.mp hk').1,shear_other h.symm _ _ hkj]
  rw [Slice.weight_apply,Slice.weight_apply,← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun k => x k * y k) (mem_univ i),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    ← sum_erase_add _ (fun k => x k * y k) (mem_erase.mpr ⟨h.symm,mem_univ _⟩)]
  change (∑ k ∈ (univ.erase i).erase j, v k * w k) + _ + _ = _
  rw [part,shear_same,shear_same,shear_other h _ _ h.symm,shear_other h.symm _ _ h]
  ring

theorem shear_tendsto (x : E) : Tendsto (fun t => shear i j h t x) (𝓝 0) (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro k
  by_cases e : k = i
  · subst k
    simp only [shear_same]
    have he : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using ((tendsto_const_nhds (x := x i)).add (he.mul_const (x j)))
  simp only [shear_other h _ _ e]
  exact tendsto_const_nhds


end RankCompetition.NR01.Gale.Flag
