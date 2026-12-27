module

public import RankCompetition.NR01.GaleFlagConditions

/-!
# Imposing both sets of coordinate restrictions
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {S : Finset (Fin 9)} {A B : E ≃ₗ[ℝ] E}

namespace Stable

variable {P : Property}

theorem assign (h : Stable P) (hex : ∃ A B, P A B)
    (hd : S.card ≤ finrank ℝ V) :
    ∃ A B, P A B ∧ Onto V A S := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨A,B,hp⟩ := hex
    exact ⟨A,B,hp,fun _ => ⟨0,V.zero_mem,by simp⟩⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hd
    obtain ⟨A,B,hp,hS⟩ := ih (by omega)
    by_cases ho : Onto V A (insert i S)
    · exact ⟨A,B,hp,ho⟩
    obtain ⟨j,hij,hj⟩ := hS.extend hi hd ho
    have hev := h A B hp i j hij
    obtain ⟨t,ht,hpt⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ))
      (s := Set.Ioi 0)).and (hev.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨_,_,hpt,hj t (show 0 < t from ht).ne'⟩

theorem assignAll (h : Stable P) (hex : ∃ A B, P A B)
    (T : Finset (Finset (Fin 9))) (hd : ∀ S ∈ T, S.card ≤ finrank ℝ V) :
    ∃ A B, P A B ∧ ∀ S ∈ T, Onto V A S := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨A,B,hp⟩ := hex
    exact ⟨A,B,hp,by simp⟩
  | @insert S T _ ih =>
    have hT := ih (fun R hR => hd R (mem_insert_of_mem hR))
    have stable := h.both (allOn T (R := fun R A _ => Onto V A R) (fun R => one V R))
    obtain ⟨A,B,⟨hp,hold⟩,hnew⟩ := stable.assign hT (hd _ (mem_insert_self S T))
    refine ⟨A,B,hp,?_⟩
    intro R hR
    rcases mem_insert.mp hR with rfl|hR
    · exact hnew
    exact hold _ hR

theorem simultaneous (h : Stable P) (hex : ∃ A B, P A B)
    (hV : finrank ℝ V = 6) (hW : finrank ℝ W = 6) :
    ∃ A B, P A B ∧ General (V.map A.toLinearMap) ∧ General (W.map B.toLinearMap) := by
  let T := (univ : Finset (Fin 9)).powersetCard 6
  have hv : ∀ S ∈ T, S.card ≤ finrank ℝ V :=
    fun S hs => ((mem_powersetCard.mp hs).2.trans hV.symm).le
  have hw : ∀ S ∈ T, S.card ≤ finrank ℝ W :=
    fun S hs => ((mem_powersetCard.mp hs).2.trans hW.symm).le
  obtain ⟨A,B,hp,hl⟩ := h.assignAll hex T hv
  have stable := (h.both (allOn T (R := fun R A _ => Onto V A R) (fun R => one V R))).swap
  obtain ⟨B',A',⟨hp',hl'⟩,hr'⟩ := stable.assignAll ⟨B,A,hp,hl⟩ T hw
  exact ⟨A',B',hp',fun S hs =>
      (hl' S (mem_powersetCard.mpr ⟨subset_univ _,hs⟩)).basis (hV.trans hs.symm),
    fun S hs => (hr' S (mem_powersetCard.mpr ⟨subset_univ _,hs⟩)).basis (hW.trans hs.symm)⟩

end Stable


end RankCompetition.NR01.Gale.Flag
