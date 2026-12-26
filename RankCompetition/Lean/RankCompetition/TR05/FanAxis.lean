module

public import RankCompetition.TR05.FanNeighbor

/-!
In the triangular basis, an angular derivative is a difference
of two points in one factor fiber. All other factors stay fixed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} (p : Full n)

theorem lift_update (a : Cell n S) (i j : Coord p S) :
    lift (chart p S) (Function.update a i.1 i.2.val) j =
      if j = i then 1 else lift (chart p S) (Function.update a i.1 (p i.1)) j := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  by_cases he : j=i
  · subst j
    simp [lift,chart,Subtype.ext_iff,v.property.symm,eq_comm]
  simp [lift,chart,he]

theorem lift_away (a : Cell n S) (i j : Coord p S) (h : j.1 ≠ i.1) (w : Fin (n i.1)) :
    lift (chart p S) (Function.update a i.1 w) j = lift (chart p S) a j := by
  simp [lift,chart,h]

theorem at_axis (a : Cell n S) (i : Coord p S) :
    (chart p S).der (lift (chart p S) a) (Pi.single i 1) =
      point (chart p S) (Function.update a i.1 i.2.val) -
      point (chart p S) (Function.update a i.1 (p i.1)) := by
  funext q
  simp only [Chart.der_apply,Chart.d,point,Pi.sub_apply,Chart.val,Chart.m]
  change (∑ j ∈ mask p S q, _ ) =
    (∏ j ∈ mask p S q, lift (chart p S) (Function.update a i.1 i.2.val) j) -
    ∏ j ∈ mask p S q, lift (chart p S) (Function.update a i.1 (p i.1)) j
  by_cases hi : i ∈ mask p S q
  · rw [sum_eq_single_of_mem i hi,← prod_erase_mul _ _ hi,← prod_erase_mul _ _ hi]
    · have hh : (∏ j ∈ (mask p S q).erase i,
          lift (chart p S) (Function.update a i.1 i.2.val) j) =
          ∏ j ∈ (mask p S q).erase i, lift (chart p S) a j := by
        refine prod_congr rfl ?_
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact lift_away p a i j (fun he => hne ((bij p S q).2.1 hj hi he)) _
      rw [hh,lift_update]
      have hz : lift (chart p S) (Function.update a i.1 (p i.1)) i = 0 := by
        simp [lift,chart,i.2.property.symm]
      simp [hz]
      refine prod_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [mem_erase];rfl
    intro j _ hj
    simp [hj]
  have he : (∏ j ∈ mask p S q, lift (chart p S) (Function.update a i.1 i.2.val) j) =
      ∏ j ∈ mask p S q, lift (chart p S) (Function.update a i.1 (p i.1)) j := by
    refine prod_congr rfl ?_
    intro j hj
    rw [lift_update,ite_eq_right (ne_of_mem_of_not_mem hj hi)]
  rw [he,sub_self]
  exact sum_eq_zero fun j hj => by simp [ne_of_mem_of_not_mem hj hi]

end Vertices

end RankCompetition.TR05.Fan
