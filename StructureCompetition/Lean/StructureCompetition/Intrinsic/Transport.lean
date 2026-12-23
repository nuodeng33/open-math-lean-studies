module

public import StructureCompetition.Intrinsic.NearbyNorms

/-! Transporting tests and outputs by an isometry and pooling a family into a single strategy. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace FiniteMenus
open Classical
variable {X : Type} [PseudoMetricSpace X] {ι : Type}

open Metric
variable {Y : Type} [PseudoMetricSpace Y] {e : X → Y}

lemma cost_isometric (he : Isometry e) (S : ι → Set X) (K : Set X) (T : Finset ι)
    (ht : T.Nonempty) :
    menuErr (fun i => e '' S i) (e '' K) T ht = menuErr S K T ht := by
  rw [menuErr,menuErr,image_image]
  have eq : (fun x => menuPointErr (fun i => e '' S i) T ht (e x)) =
      menuPointErr S T ht := by
    funext x
    simp only [menuPointErr,strategyErr_eq_infDist_S,infDist_image he]
  rw [eq]

theorem transport (he : Isometry e) (S : ι → Set X) (K : Set X) :
    (∀ j, W (fun i => e '' S i) (e '' K) j = W S K j) ∧
      W_inf (fun i => e '' S i) (e '' K) = W_inf S K := by
  constructor
  · intro j
    simp only [W,cost_isometric he]
  rw [W_inf,W_inf,image_image,globalClosure,globalClosure,← image_iUnion]
  simp only [infDist_closure,infDist_image he]

theorem single_pool (S : ι → Set X) {K : Set X} (hk : IsCompact K) (hn : K.Nonempty) :
    W (fun _ : Unit => ⋃ i, S i) K 1 = W_inf S K := by
  let A := fun _ : Unit => ⋃ i, S i
  have exactOne (T : Finset Unit) (ht : T.Nonempty) : menuErr A K T ht = W_inf S K := by
    have e : T = {()} := by
      obtain ⟨u,hu⟩ := ht
      ext x
      rw [Subsingleton.elim x u]
      exact ⟨fun _ => by simp,fun _ => hu⟩
    subst T
    rw [menuErr,W_inf]
    apply congrArg sSup
    apply congrArg (fun f : X → ℝ => f '' K)
    funext x
    simp only [menuPointErr,Finset.inf'_singleton,strategyErr,closedAttainable,
      globalClosure,A]
  refine le_antisymm ?_ ?_
  · exact (W_le_menuErr A hk hn {()} (Finset.singleton_nonempty ()) (by simp :
      ({()} : Finset Unit).card ≤ 1)).trans_eq (exactOne _ _)
  apply le_csInf (W_set_nonempty A K le_rfl)
  rintro _ ⟨T,ht,_,rfl⟩
  exact (exactOne T ht).ge

end FiniteMenus

end
end StructureCompetition.Intrinsic
