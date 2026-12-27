module

public import RankCompetition.NR01.GaleFlagStable

/-!
# Increasing the number of freely assignable coordinates
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {S : Finset (Fin 9)} {A B : E ≃ₗ[ℝ] E}

theorem direction (V : Submodule ℝ E) (A : E ≃ₗ[ℝ] E) (h : S.card < finrank ℝ V) :
    ∃ u ∈ V, (∀ k ∈ S, A u k = 0) ∧ ∃ j, A u j ≠ 0 := by
  let T := V.map A.toLinearMap
  have hd : finrank ℝ V = finrank ℝ T := (A.submoduleMap V).finrank_eq
  have hnd : ¬ Slice.Determines T S := by
    intro hdet
    have he := LinearMap.finrank_le_finrank_of_injective hdet.inj
    rw [finrank_pi,Fintype.card_coe,← hd] at he
    exact h.not_ge he
  unfold Slice.Determines at hnd
  push Not at hnd
  obtain ⟨z,hz,hz₀,hz'⟩ := hnd
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hz
  exact ⟨u,hu,hz₀,by by_contra! hn;exact hz' (funext hn)⟩

theorem Onto.more (h : Onto V A S) {u : E} (hu : u ∈ V)
    (hu₀ : ∀ k ∈ S, A u k = 0) {i : Fin 9} (hi : A u i ≠ 0) :
    Onto V A (insert i S) := by
  intro y
  obtain ⟨v,hv,hv'⟩ := h y
  let r := (y i - A v i) / A u i
  refine ⟨v+r • u,V.add_mem hv (V.smul_mem r hu),?_⟩
  intro k hk
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases mem_insert.mp hk with rfl|hk'
  · rw [show r*A u k = y k - A v k from div_mul_cancel₀ _ hi,add_sub_cancel]
  rw [hu₀ _ hk',mul_zero,add_zero,hv' _ hk']

theorem Onto.extend (h : Onto V A S) {i : Fin 9} (hi : i ∉ S)
    (hd : S.card < finrank ℝ V) (hn : ¬ Onto V A (insert i S)) :
    ∃ j : Fin 9, ∃ e : i ≠ j, ∀ t : ℝ, t ≠ 0 →
      Onto V (A.trans (shear i j e t)) (insert i S) := by
  obtain ⟨u,hu,hu₀,j,hj⟩ := direction V A hd
  have hi₀ : A u i = 0 := Classical.byContradiction fun h' => hn (h.more hu hu₀ h')
  have e : i ≠ j := fun h => hj (h ▸ hi₀)
  refine ⟨j,e,?_⟩
  intro t ht
  have he : Onto V (A.trans (shear i j e t)) S := by
    intro y
    obtain ⟨v,hv,hv'⟩ := h y
    refine ⟨v,hv,fun k hk => ?_⟩
    exact (shear_other e t _ (show k ≠ i from fun eq => hi (eq ▸ hk))).trans (hv' k hk)
  apply he.more hu
  · intro k hk
    exact (shear_other e t _ (show k ≠ i from fun eq => hi (eq ▸ hk))).trans (hu₀ k hk)
  change shear i j e t (A u) i ≠ 0
  rw [shear_same,hi₀,zero_add]
  exact mul_ne_zero ht hj


end RankCompetition.NR01.Gale.Flag
