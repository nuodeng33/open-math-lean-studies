module

public import StructureCompetition.CubicTransition.PathGrid

/-! Finite costs and empirical distributions on the normalized grid. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t α c : ℝ}
variable {d k : ℕ → ℕ} {height scale : ℕ → ℝ} {M : Menu} {P : CutPath n}

variable {T : Finset (Fin (n+1))}

lemma cut_value_nonneg (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (hne : T.Nonempty) :
    0 ≤ menuValue b t T :=
  (menuValue_greatest_success ht hb hn hne).2 (.inl rfl)

lemma edge_value_nonneg (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    (s : Role) (p q : Fin (n+1)) : 0 ≤ edgeValue b t s p q := by
  unfold edgeValue
  split_ifs
  · exact cut_value_nonneg ht hb hn (isolatedEndMenu_nonempty _)
  · exact cut_value_nonneg ht hb hn (isolatedEndMenu_nonempty _)
  · exact cut_value_nonneg ht hb hn (isolatedGapMenu_nonempty _ _)

theorem value_eq (ht : 1 ≤ t) (hb : 0 ≤ height N) (hs : 0 ≤ scale N) (hn : 0 < d N)
    {P : CutPath (d N)} (h : Tracks M P) :
    (edgeProblem d k height scale t).value N M =
      scale N * (menuValue (height N) t P.menu) ^ t := by
  have hv := P.path_maximum ht hb hn
  let A := edgeProblem d k height scale t
  apply le_antisymm
  · apply (A.value_le_iff N M _).mpr
    intro i hi
    have he := hv.2 ((pathCosts_iff hn h _).mpr ⟨i,hi,rfl⟩)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (edge_value_nonneg ht hb hn _ _ _) he (by linarith)) hs
  · obtain ⟨i,hi,he⟩ := (pathCosts_iff hn h _).mp hv.1
    rw [he]
    exact A.edgeCost_le N M hi

theorem optimum_eq (ht : 1 ≤ t) (hb : 0 ≤ height N) (hs : 0 ≤ scale N)
    (hn : 0 < d N) (hk : 1 ≤ k N) {K : Set (Schatten 𝕜 (d N) ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    (edgeProblem d k height scale t).optimum N =
      scale N * (W (normCut ht (height N)) K (k N)) ^ t := by
  let A := edgeProblem d k height scale t
  have hm := menuCosts_least ht hb hn hK hSK hKB hk
  obtain ⟨U,hU,hc,he⟩ := hm.1
  let Q := CutPath.ofMenu U hU
  have hQ : A.Valid N (gridMenu hn Q) := gridMenu_valid hn hc
  have hv := value_eq (k := k) ht hb hs hn (gridMenu_tracks hn Q)
  rw [show Q.menu = U from CutPath.ofMenu_menu U hU,he] at hv
  apply le_antisymm ((A.optimum_le N _ hQ).trans_eq hv)
  apply le_csInf (show (A.values N).Nonempty from ⟨_,_,hQ,rfl⟩)
  rintro _ ⟨m,hm',rfl⟩
  obtain ⟨R,hR,htr⟩ := path_of_valid hn hm'
  rw [value_eq ht hb hs hn htr]
  have hlo := hm.2 (show menuValue (height N) t R.menu ∈ menuCosts (d N) (k N) (height N) t from
    ⟨R.menu,R.nonempty,R.card.trans_le hR,rfl⟩)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    ((cut_value_nonneg ht hb hn hU).trans_eq he) hlo (by linarith)) hs

theorem cubic_optimum_eq (ht : 1 ≤ t) (ha : 0 < a) (he : 2*a^3 = height N)
    (hs : 0 ≤ scale N) (hn : 0 < d N) (hk : 1 ≤ k N)
    {K : Set (Schatten 𝕜 (d N) ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    (edgeProblem d k height scale t).optimum N =
        scale N * W_R (cubic ht a) K (k N) ^ t ∧
    (edgeProblem d k height scale t).optimum N =
        scale N * W_M (cubic ht a) K (k N) ^ t := by
  obtain ⟨hr,hm⟩ := (cubic_menus ht ha hK (test_nonempty ht hn hSK)).2.2 _ hk
  have hb : 0 ≤ height N := he ▸ (show 0 ≤ 2*a^3 by positivity)
  rw [hr,hm,he,optimum_eq ht hb hs hn hk hK hSK hKB]
  exact ⟨rfl,rfl⟩

noncomputable def cutCDF (T : Finset (Fin (n+1))) (x : ℝ) : ℝ :=
  ((T.filter fun p => position p ≤ x).card:ℝ) / T.card

theorem empirical_eq (h : Tracks M P) : M.empirical = cutCDF P.menu := by
  funext x
  rw [Menu.empirical,cutCDF,P.card,h.1]
  congr 2
  rw [Menu.countLE,h.1]
  let S := (Finset.range P.length).filter fun i => M.node (i+1) ≤ x
  let f := fun i => fun hi : i ∈ S =>
    (⟨i,Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ : Fin P.length)
  refine Finset.card_bij (fun i hi => P.node (f i hi)) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.mpr ⟨P.node_mem _,?_⟩
    rw [← h.2]
    exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj he
    exact congrArg Fin.val (P.node.injective he)
  · intro p hp
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,rfl⟩ := (P.mem_menu p).mp hp
    exact ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,(h.2 i).trans_le hp'⟩,rfl⟩

end StructureCompetition.CubicTransition
