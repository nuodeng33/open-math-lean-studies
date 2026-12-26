module

public import RA18.LinkSphere
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Option

/-! A competition bound for the completion regions themselves.
At rank three with six labels, even five fixed pairs have strictly positive error. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Link

open StructureCompetition

abbrev target (r : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1

theorem available (hr : 1 ≤ r) (hf : Fills A w univ) : Nonempty (Ready A w) := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hn : (target r).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨b,hb⟩ := hn
  obtain ⟨T,_⟩ := Set.mem_iUnion₂.mp (weak_cover hf hb)
  exact ⟨T⟩

theorem zero_menu (hm : Minimum A w) (hr : 1 ≤ r) (hf : Fills A w univ)
    {j : ℕ} (hj : 1 ≤ j) :
    W (cap A w) (target r) j ≤ 0 ↔
      ∃ U : Finset (Ready A w), U.Nonempty ∧ U.card ≤ j ∧ Fills A w U := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let _ := available hr hf
  have hc : IsCompact (target r) := isCompact_sphere _ _
  have hn : (target r).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have eq (T : Ready A w) : {b | strategyErr (cap A w) T b ≤ 0} = cap A w T := by
    ext b
    rw [Set.mem_ofPred_eq,strategyErr_eq_infDist_S,
      (cap_closed T).mem_iff_infDist_zero (cap_nonempty T)]
    exact ⟨fun h => le_antisymm h Metric.infDist_nonneg,fun h => h.le⟩
  rw [W_le_iff_closed_nbhd_cover (cap A w) hc hn hj 0]
  simp_rw [eq]
  exact ⟨fun ⟨U,hU,hj',h⟩ => ⟨U,hU,hj',strict_cover hm h⟩,
    fun ⟨U,hU,hj',h⟩ => ⟨U,hU,hj',weak_cover h⟩⟩

theorem threshold (hm : Minimum A w) (hr : 1 ≤ r)
    (ht : ∑ i, w i < 1) (hu : ∀ i, sq (A i) = 1) (hf : Fills A w univ) :
    W_inf (cap A w) (target r) = 0 ∧
      ∀ j : ℕ, 1 ≤ j → j * (Fintype.card ι-r) < Fintype.card ι * r →
        0 < W (cap A w) (target r) j := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let _ := available hr hf
  have hc : IsCompact (target r) := isCompact_sphere _ _
  have hn : (target r).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  constructor
  · have hu' : (univ : Finset (Ready A w)).Nonempty := univ_nonempty
    have hj : 1 ≤ (univ : Finset (Ready A w)).card := card_pos.mpr hu'
    exact le_antisymm ((W_inf_le_W _ hc hn cap_nonempty hj).trans
      ((zero_menu hm hr hf hj).mpr ⟨univ,hu',le_rfl,hf⟩)) (W_inf_nonneg _ hc hn)
  intro j hj hj'
  by_contra! he
  obtain ⟨U,_,hU,hfill⟩ := (zero_menu hm hr hf hj).mp he
  exact hj'.not_ge ((count hm ht hu hfill).trans (Nat.mul_le_mul_right _ hU))

theorem rank_three_menu {A : Frame 6 3} {w : Fin 6 → ℝ} (he : Extremal A w)
    (hu : ∀ i, sq (A i) = 1) :
    W_inf (cap A w) (target 3) = 0 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 5 → 0 < W (cap A w) (target 3) j := by
  have hf := all_fill he.minimum he.independent (by rw [Fintype.card_fin]) hu
  obtain ⟨hz,hp⟩ := threshold he.minimum he.posRank he.budget hu hf
  refine ⟨hz,fun j hj hj' => hp j hj ?_⟩
  rw [Fintype.card_fin]
  omega

end Link
end RA18.Weight
