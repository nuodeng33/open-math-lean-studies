module

public import LogRank.DualBandFrontier

/-! Apply the two thresholds directly to the unrestricted Grassmannian menu of the communication matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Module

variable [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem words (f : X → Y → Bool) (v : Y → ℝ) (hv : v ∈ targets f) :
    ∃ w, v = bit w := by
  rcases targets_cases hv with rfl|⟨x,rfl⟩
  · exact ⟨fun _ => false,by ext;simp [bit]⟩
  exact ⟨f x,by ext;simp [bit,bitMatrix_apply]⟩

omit [Fintype X] in
theorem Fits.upper {L : FreeIndex Y d} {r : ℝ} {w : Y → Bool}
    (hr : 0 ≤ r) (hw : Fits L.val w r) : strategyErr (freeStrategy Y d) L (bit w) ≤ r := by
  obtain ⟨v,hv,he⟩ := hw
  rw [strategyErr_eq_infDist_S]
  apply (Metric.infDist_le_dist_of_mem (show v ∈ freeStrategy Y d L from hv)).trans
  rw [dist_pi_le_iff hr]
  intro i
  rw [Real.dist_eq]
  exact he i

theorem via {r : ℝ} (hr : 0 ≤ r) (T : Finset (FreeIndex Y d))
    (hn : T.Nonempty) (hc : T.card ≤ j) (h : ∀ w, ∃ L ∈ T, Fits L.val w r) :
    freeMenuError f d j ≤ r := by
  refine (W_le_menuErr _ (targets_compact f) (targets_nonempty f) T hn hc).trans ?_
  rw [menuErr_le_iff _ (targets_nonempty f) _ hn _ (targets_compact f)]
  intro v hv
  obtain ⟨w,rfl⟩ := words f v hv
  obtain ⟨L,hL,hf⟩ := h w
  exact (inf'_le (f := fun i => strategyErr (freeStrategy Y d) i (bit w)) hL).trans
    (Fits.upper hr hf)

theorem two_le (f : X → Y → Bool) (hn : 4 ≤ Fintype.card Y)
    (hd : Fintype.card Y ≤ d+1) : freeMenuError f d 2 ≤ 1/6 := by
  obtain ⟨U,V,hu,hv,h⟩ := middle hn
  let a : FreeIndex Y d := ⟨U,by omega⟩
  let b : FreeIndex Y d := ⟨V,by omega⟩
  apply via (by norm_num) {a,b} (insert_nonempty ..) ((card_insert_le ..).trans (by simp))
  intro w
  rcases h w with he|he
  · exact ⟨a,by simp,he⟩
  exact ⟨b,by simp,he⟩

omit [Fintype X] in
theorem Fails.lower {L : FreeIndex Y d} {r : ℝ} {w : Y → Bool}
    (h : Fails L.val w r) : r ≤ strategyErr (freeStrategy Y d) L (bit w) := by
  rw [strategyErr_eq_infDist_S,Metric.le_infDist (freeStrategy_nonempty _ _ _)]
  intro v hv
  obtain ⟨i,hi⟩ := h v hv
  exact hi.trans (by rw [← Real.dist_eq];exact dist_le_pi_dist (bit w) v i)

end LogRank.DualBand
