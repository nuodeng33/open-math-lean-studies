module

public import RankCompetition.NR01.GaleFlagSlice

/-!
# Coordinate genericity of the normalized slice
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {V W : Submodule ℝ E} {u v b c x y : E} {R S : Finset (Fin 9)}

theorem General.active_le (g : General V) (hx : x ∈ V) (hn : x ≠ 0) :
    (active x).card ≤ 5 := by
  by_contra! h
  obtain ⟨S,_,hs,hc⟩ := exists_subsuperset_card_eq (empty_subset (active x))
    (by simp : (∅ : Finset (Fin 9)).card ≤ 6) h
  exact hn ((determines_of_inj (g S hc).1) x hx fun _ h => mem_active.mp (hs h))

theorem General.partial (g : General V) (hs : S.card ≤ 6) :
    Function.Surjective (restr V S) := by
  obtain ⟨T,hst,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (by rw [card_univ,Fintype.card_fin];decide)
  intro z
  obtain ⟨y,rfl⟩ := evalOn_surjective S z
  obtain ⟨v,hv⟩ := (g _ ht).2 (evalOn _ T y)
  exact ⟨v,funext fun i => congrFun hv ⟨i,hst i.property⟩⟩

theorem Anchor.generic (h : Anchor V u b) (g : General V) :
    Generic (tangent V u) b := by
  intro S hs
  obtain ⟨z,hz⟩ := hs
  let x := b - z.val
  have hx : x - b ∈ tangent V u := by
    rw [show x - b = -z.val by unfold x;abel]
    exact (tangent V u).neg_mem z.property
  obtain ⟨hV,hm⟩ := (h.normalized x).mp hx
  have hz' (k : S) : x k = 0 := sub_eq_zero.mpr (congrFun hz k).symm
  have hsub : S ⊆ active x := fun i hi => mem_active.mpr (hz' ⟨i,hi⟩)
  have hn : x ≠ 0 := fun e => by rw [e,map_zero] at hm; exact zero_ne_one hm
  have hle := (card_le_card hsub).trans (g.active_le hV hn)
  intro y
  obtain ⟨v,hv⟩ := g.partial (show S.card ≤ 6 by omega) y
  let w := v.val - weight u v.val • x
  have hw : w ∈ tangent V u := by
    refine ⟨V.sub_mem v.property (V.smul_mem _ hV),LinearMap.mem_ker.mpr ?_⟩
    simp [w,hm]
  refine ⟨⟨w,hw⟩,?_⟩
  funext i
  change v.val i - weight u v.val * x i = y i
  rw [hz',mul_zero,sub_zero]
  exact congrFun hv i

theorem Anchor.simple (h : Anchor V u b) (g : General V)
    (x : Points (tangent V u) b) : BasisSet (tangent V u) (active x.val) :=
  (h.generic g).basis x.property

theorem Anchor.active_card (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (x : Points (tangent V u) b) : (active x.val).card = 5 :=
  (h.simple g x).card.trans (h.dim hd)

theorem Anchor.vertex_iff (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (x : E) : Vertex (tangent V u) b x ↔
      x ∈ V ∧ (∀ i, 0 ≤ x i) ∧ weight u x = 1 ∧ (active x).card = 5 := by
  constructor
  · intro hv
    obtain ⟨hx,hp,hm⟩ := (h.feasible x).mp hv.1
    exact ⟨hx,hp,hm,h.active_card g hd ⟨x,hv⟩⟩
  rintro ⟨hx,hp,hm,hc⟩
  have hf := (h.feasible x).mpr ⟨hx,hp,hm⟩
  have he : finrank ℝ (tangent V u) = finrank ℝ (active x → ℝ) := by
    rw [h.dim hd,finrank_pi,Fintype.card_coe,hc]
  have hs := (h.generic g).surj hf.1 (Subset.refl (active x))
  exact ⟨hf,determines_of_inj
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs)⟩


end RankCompetition.NR01.Gale.Flag
