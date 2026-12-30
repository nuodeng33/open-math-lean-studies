import KSFullSingleTestQueries

namespace KSSingleTest
open CategoryTheory KSProductEnd KSPointUpper KSPointMiss
open scoped Matrix Manifold ContDiff
noncomputable section

open KSReceipt (Tables)
open KSPointPlan (sites count source)
open KSGrid (Labels)
open KSOctet (space)
open KSVisibleProduct (subset)
open scoped KSTag KSOctet KSRealStalk KSSlit
variable (D : Tables) {J : Type} [Fintype J]

open KSJointCuts (stalk)
open scoped Classical

def checker (f : Arrow) : List space → Tree
  | [] => .stop true
  | z::zs => .ask z (fun a => if a=(stalk z).map f then checker f zs else .stop false)

theorem run (f g : Arrow) (xs : List space) :
    result g (checker f xs)=true ↔ ∀ z ∈ xs, (stalk z).map f=(stalk z).map g := by
  induction xs with
  | nil => simp [checker,result]
  | cons z zs ih =>
    rw [checker,result]
    by_cases e : (stalk z).map g=(stalk z).map f
    · rw [ite_eq_left e,ih]
      simp [e]
    rw [ite_eq_right e,result]
    simp [Ne.symm e]

theorem own (f : Arrow) (xs : List space) : path f (checker f xs)=xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih => rw [checker,path,ite_eq_left rfl,ih]

theorem itinerary {A B : Type} [Fintype A] (s : A → B) :
    ∃ xs : List B, (∀ r, s r ∈ xs) ∧ xs.length=Fintype.card A := by
  refine ⟨(Finset.univ : Finset A).toList.map s,?_,?_⟩
  · exact fun r => List.mem_map.mpr ⟨r,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  rw [List.length_map,Finset.length_toList,Finset.card_univ]

def probes : List space := (itinerary sites).choose

theorem visits (r : Labels) : sites r ∈ probes := (itinerary sites).choose_spec.1 r

theorem adaptiveUpper : ∃ t, sound t ∧ result (arrow D) t=true ∧ (path (arrow D) t).length=count := by
  refine ⟨checker (arrow D) probes,?_,?_,?_⟩
  · intro g _ h
    exact upper D g (fun j => (run _ _ _).mp h _ (visits j))
  · exact (run _ _ _).mpr (fun _ _ => rfl)
  rw [own,probes,(itinerary sites).choose_spec.2,KSPointPlan.size]

theorem accepted (t : Tree) (a : sound t) (b : result (arrow D) t=true) :
    certificate (path (arrow D) t).get (arrow D) := by
  intro g w e
  apply a _ w
  have y : ∀ z ∈ path (arrow D) t, (stalk z).map (arrow D)=(stalk z).map g := by
    intro z m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact e i
  exact (replay (arrow D) g t y).1.symm.trans b

theorem adaptiveLower (t : Tree) (a : sound t) (b : result (arrow D) t=true) :
    count ≤ (path (arrow D) t).length := by
  simpa only [Fintype.card_fin] using bound _ D (accepted D t a b)

end
end KSSingleTest