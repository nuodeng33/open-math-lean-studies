module

public import StructureCompetition.Angular.ClosedOutputs

/-! Distances to conical closed outputs scale exactly in every finite-dimensional real norm. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set F}
variable [ProperSpace F] {t : ℝ}

theorem Conical.distance_bound (h : Conical A) (hc : IsClosed A) (hn : A.Nonempty)
    (ht : 0≤t) (x : F) : infDist (t • x) A≤t*infDist x A := by
  obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hn x
  apply (infDist_le_dist_of_mem (h t ht y hy)).trans
  rw [he,dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]

theorem Conical.distance (h : Conical A) (hc : IsClosed A) (hn : A.Nonempty)
    (ht : 0≤t) (x : F) : infDist (t • x) A=t*infDist x A := by
  refine le_antisymm (h.distance_bound hc hn ht x) ?_
  rcases ht.eq_or_lt with rfl|hp
  · rw [zero_mul]
    exact infDist_nonneg
  have hh := h.distance_bound hc hn (inv_pos.mpr hp).le (t • x)
  rw [inv_smul_smul₀ hp.ne'] at hh
  exact (mul_le_mul_of_nonneg_left hh ht).trans_eq
    (by rw [←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul])

variable {I : Type*} {S : I → Set F}

theorem radial_menu_bound (hs : ∀ i, Conical (closure (S i))) (hn : ∀ i, (S i).Nonempty)
    (T : Finset I) (ht : T.Nonempty) (x : F) (h : 0≤t) :
    menuPointErr S T ht (t • x)≤t*menuPointErr S T ht x := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' ht (fun i => strategyErr S i x)
  rw [menuPointErr,menuPointErr,he]
  refine (Finset.inf'_le _ hi).trans ?_
  exact (hs i).distance_bound isClosed_closure (hn i).closure h x

end
end StructureCompetition.Angular
