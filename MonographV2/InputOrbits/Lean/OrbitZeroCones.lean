import OrbitZeroTests
import OrbitZeroHigh

/-! Interior and failure of density on the full exact-degree locus. -/

namespace MF25.OrbitZero
open Polynomial StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section

set_option maxHeartbeats 700000

variable {P Q : ℝ[X] → Prop} {r : ℕ}

theorem image_union : image (fun p => P p ∨ Q p) r = image P r ∪ image Q r := by
  ext x
  constructor
  · rintro ⟨p,h,d,n,aff⟩
    rcases h with h|h
    · exact Or.inl ⟨p,h,d,n,aff⟩
    exact Or.inr ⟨p,h,d,n,aff⟩
  rintro (⟨p,h,d,n,aff⟩ | ⟨p,h,d,n,aff⟩)
  · exact ⟨p,Or.inl h,d,n,aff⟩
  exact ⟨p,Or.inr h,d,n,aff⟩

lemma cSix : Continuous signSix := by unfold signSix;fun_prop
lemma cEight : Continuous signEight := by unfold signEight;fun_prop

theorem A_open_six : (interior (image A 6)).Nonempty := by
  have op : IsOpen (domain 6 ∩ {x | signSix x < 0}) :=
    (domain_open _).inter (isOpen_lt cSix continuous_const)
  have sub : domain 6 ∩ {x | signSix x < 0} ⊆ image A 6 :=
    fun _ hx => (A_iff hx.1).mpr hx.2
  let x : VectorAt 6 := fun i => if i.val=4 then -1 else 1
  refine ⟨x,interior_maximal sub op ⟨one_ne_zero,?_⟩⟩
  change signSix x < 0
  norm_num [signSix,x]

theorem B_six_nowhere : interior (closure (image B 6)) = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun h =>
    B_six_thin.closure.no_open isOpen_interior h interior_subset

theorem B_six_no_interior : ¬ (interior (image B 6)).Nonempty :=
  fun h => B_six_thin.no_open isOpen_interior h interior_subset

theorem both_six_miss :
    ¬ domain 6 ⊆ closure (image (fun p => A p ∨ B p) 6) := by
  have miss : closure (image A 6) ⊆ {x | signSix x ≤ 0} :=
    closure_minimal (fun _ hx => ((A_iff (image_domain hx)).mp hx).le)
      (isClosed_le cSix continuous_const)
  have op : IsOpen (domain 6 ∩ {x | 0 < signSix x}) :=
    (domain_open _).inter (isOpen_lt continuous_const cSix)
  have ne : (domain 6 ∩ {x | 0 < signSix x}).Nonempty := by
    refine ⟨fun _ => 1,one_ne_zero,?_⟩
    change 0 < signSix (fun _ => 1)
    norm_num [signSix]
  rw [image_union,closure_union]
  intro h
  apply B_six_thin.closure.no_open op ne
  exact fun _ hx => (h hx.1).resolve_left (fun z => (show 0 < signSix _ from hx.2).not_ge (miss z))

theorem S_open_eight : (interior (image S 8)).Nonempty := by
  have op : IsOpen (domain 8 ∩ {x | 0 < signEight x}) :=
    (domain_open _).inter (isOpen_lt continuous_const cEight)
  have sub : domain 8 ∩ {x | 0 < signEight x} ⊆ image S 8 := by
    intro x hx
    exact (S_iff hx.1).mpr (show 0 < signEight x from hx.2).le
  let x : VectorAt 8 := fun i => if i.val=6 then -1 else 1
  refine ⟨x,interior_maximal sub op ⟨one_ne_zero,?_⟩⟩
  change 0 < signEight x
  norm_num [signEight,x]

theorem S_eight_miss : ¬ domain 8 ⊆ closure (image S 8) := by
  have miss : closure (image S 8) ⊆ {x | 0 ≤ signEight x} :=
    closure_minimal (fun _ hx => (S_iff (image_domain hx)).mp hx)
      (isClosed_le continuous_const cEight)
  intro sub
  have h : 0 ≤ signEight (fun _ => 1) := miss (sub one_ne_zero)
  norm_num [signEight] at h

#print axioms A_open_six
#print axioms B_six_nowhere
#print axioms B_six_no_interior
#print axioms both_six_miss
#print axioms S_open_eight
#print axioms S_eight_miss

end
end MF25.OrbitZero
