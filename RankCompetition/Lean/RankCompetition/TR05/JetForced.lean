module

public import RankCompetition.TR05.JetPerturb

/-!
Failure to gain the next value coefficient forces every next angular coefficient into the same space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q : Type} [DecidableEq K] (H : Chart K Q)
    (U : Submodule ℝ (Q → ℝ)) {q l m : ℕ} (p : K → ℝ[X])

theorem preserve_window (k : K) (h₁ : q ≤ m) (h₂ : l ≤ q+m) :
    window H U q l (perturbCoord p k m) = window H U q l p := by
  apply le_antisymm
  · refine window_le _ _ _ _ _ (old_window ..) ?_ ?_
    · intro j hj
      rw [perturbCoord_coeff]
      refine Submodule.add_mem _ (window_base _ _ _ _ _ hj) ?_
      split
      · exact window_angle _ _ _ _ _ k (by omega)
      exact Submodule.zero_mem _
    intro w j hj
    rw [perturbCoord_angle _ _ _ _ _ (by omega)]
    exact window_angle _ _ _ _ _ _ hj
  have ha (w : K) (j : ℕ) (hj : j < q) :
      term (anglePoly H.mask p w) j ∈ window H U q l (perturbCoord p k m) := by
    rw [← perturbCoord_angle H p k m w (by omega : j < m)]
    exact window_angle _ _ _ _ _ _ hj
  refine window_le _ _ _ _ _ (old_window ..) ?_ ha
  intro j hj
  have he := window_base H U q l (perturbCoord p k m) hj
  rw [perturbCoord_coeff] at he
  apply (Submodule.add_mem_iff_left _ ?_).mp he
  split
  · exact ha k _ (by omega)
  exact Submodule.zero_mem _

theorem angle_forced [Fintype Q] (k : K) (hq : 2*q ≤ l) {d : ℕ}
    (hd : d ≤ finrank ℝ (window H U q l p))
    (hw : ∀ f, finrank ℝ (window H U q (l+1) f) ≤ d) :
    term (anglePoly H.mask p k) q ∈ window H U q l p := by
  let f := perturbCoord p k (l-q)
  have he : window H U q l f = window H U q l p :=
    preserve_window _ _ _ _ (by omega) (by omega)
  have hy := window_member H U q l f (by rw [he];exact hd) (hw f)
  rw [he,perturbCoord_coeff,ite_eq_left (Nat.sub_le _ _),
    show l-(l-q)=q by omega] at hy
  exact (Submodule.add_mem_iff_right _ (window_member H U q l p hd (hw p))).mp hy

end RankCompetition.TR05.Jet
