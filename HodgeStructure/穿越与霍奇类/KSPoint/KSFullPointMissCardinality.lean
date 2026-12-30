import KSFullEraseSourcesDifferential

namespace KSPointMiss
open CategoryTheory KSEraseSources KSProductEnd
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space)
open KSVisibleProduct (subset)
open KSPointPlan (source count)
open KSJointCuts (stalk)
open KSReceipt (Tables)
open KSTag (actual Selection)
open KSFragment (cell)
open KSPointUpper (agrees Arrow)
open scoped KSTag Classical KSOctet KSRealStalk KSSlit KSJointCuts
variable {J : Type} [Fintype J] (probe : J → space) (D : Tables)

abbrev Sources := actual source

theorem existsMissed : ∃ U : Finset Sources, ∀ u : Sources,
    u ∈ U ↔ ∀ j, probe j ∉ subset source u := by
  refine ⟨Finset.univ.filter (fun u => ∀ j, probe j ∉ subset source u),?_⟩
  intro u
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

def missed : Finset Sources := (existsMissed probe).choose

theorem membership (u : Sources) :
    u ∈ missed probe ↔ ∀ j, probe j ∉ subset source u :=
  (existsMissed probe).choose_spec u

theorem unseen : count - Fintype.card J ≤ (missed probe).card := by
  let L := missed probe
  have existsHit (u : {a : Sources // a ∉ L}) : ∃ j, probe j ∈ subset source u.val := by
    by_contra! h
    exact u.property ((membership probe _).mpr h)
  choose point seen using existsHit
  have inj : Function.Injective point := by
    intro a b e
    apply Subtype.ext
    apply KSVisibleProduct.unique source _ _ (probe (point a)) (seen a)
    rw [e]
    exact seen b
  have t := Fintype.card_le_of_injective point inj
  have c : Fintype.card {a : Sources // a ∉ L} = count - L.card := by
    rw [Fintype.card_subtype_compl (fun a => a ∈ L),KSPointPlan.sourceSize]
    congr 1
    exact Fintype.card_coe L
  rw [c] at t
  change count - Fintype.card J ≤ L.card
  omega

def packed : Sources ↪ Index where
  toFun u := ⟨source,u⟩
  inj' := fun _ _ e => eq_of_heq (Sigma.mk.inj e).2

def lost := (missed probe).map packed

theorem exactly (u : Sources) : (⟨source,u⟩ : Index) ∈ lost probe ↔ u ∈ missed probe :=
  Finset.mem_map' packed

theorem atSource (x : Index) (e : x ∈ lost probe) : x.1=source := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp e
  rfl

end
end KSPointMiss