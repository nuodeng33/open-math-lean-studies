module

public import StructureCompetition.ProjectionBands.Slice
public import StructureCompetition.Triangulation.Definitions
public import Mathlib.Data.List.Sort

/-! Pointwise compare-and-exchange sorting preserves continuous semialgebraic walls, including ties. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Polynomial RealProjection SemiGeometry ProjectionBands Triangulation Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def insertWall (r : Slice E) : List (Slice E) → List (Slice E)
  | [] => [r]
  | s::ss => r.base s :: insertWall (r.top s) ss

def orderedWalls : List (Slice E) → List (Slice E)
  | [] => []
  | r::rs => insertWall r (orderedWalls rs)

theorem insert_perm (x : E) (r : Slice E) (ss : List (Slice E)) :
    ((insertWall r ss).map (fun w => w.val x)).Perm (r.val x :: ss.map (fun w => w.val x)) := by
  induction ss generalizing r with
  | nil => exact .refl _
  | cons s ss ih =>
    rw [insertWall,List.map_cons,List.map_cons]
    apply (List.Perm.cons _ (ih (r.top s))).trans
    change List.Perm (min (r.val x) (s.val x)::max (r.val x) (s.val x)::_) _
    rcases le_total (r.val x) (s.val x) with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h]
    exact List.Perm.swap _ _ _

theorem insert_sorted (x : E) (r : Slice E) (ss : List (Slice E))
    (h : ss.Pairwise (fun a b => a.val x ≤ b.val x)) :
    (insertWall r ss).Pairwise (fun a b => a.val x ≤ b.val x) := by
  induction ss generalizing r with
  | nil => simp [insertWall]
  | cons s ss ih =>
    obtain ⟨lo,rest⟩ := List.pairwise_cons.mp h
    rw [insertWall,List.pairwise_cons]
    refine ⟨?_,ih _ rest⟩
    intro w hw
    have hw' := (insert_perm x (r.top s) ss).mem_iff.mp
      (List.mem_map.mpr ⟨w,hw,rfl⟩)
    change min (r.val x) (s.val x) ≤ w.val x
    rcases List.mem_cons.mp hw' with e | u
    · rw [e]
      exact (min_le_left ..).trans (le_max_left ..)
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp u
    exact (min_le_right ..).trans ((lo t ht).trans_eq eq)

theorem ordered_spec (x : E) (ss : List (Slice E)) :
    (orderedWalls ss).Pairwise (fun a b => a.val x ≤ b.val x) ∧
      ((orderedWalls ss).map (fun w => w.val x)).Perm (ss.map (fun w => w.val x)) := by
  induction ss with
  | nil => exact ⟨.nil,.nil⟩
  | cons s ss ih =>
    rw [orderedWalls,List.map_cons]
    exact ⟨insert_sorted _ _ _ ih.1,(insert_perm ..).trans (ih.2.cons _)⟩

theorem sort_walls (S : Finset (Slice E)) (hne : S.Nonempty) :
    ∃ (m : ℕ) (wall : Fin (m+1) → Slice E),
      (∀ x, Monotone (fun i => (wall i).val x)) ∧
      ∀ x r, r ∈ S → ∃ i, (wall i).val x = r.val x := by
  let L := orderedWalls S.toList
  have len : L.length = S.card := by
    simpa only [List.length_map,Finset.length_toList] using (ordered_spec (0:E) S.toList).2.length_eq
  have eq : L.length = S.card-1+1 := by have := Finset.card_pos.mpr hne;omega
  let e := finCongr eq
  refine ⟨S.card-1,fun i => L.get (e.symm i),?_,?_⟩
  · intro x i j h
    rcases h.eq_or_lt with rfl|lt
    · exact le_rfl
    exact List.pairwise_iff_getElem.mp (ordered_spec x S.toList).1
      _ _ (e.symm i).isLt (e.symm j).isLt lt
  intro x r hr
  have mem := (ordered_spec x S.toList).2.mem_iff.mpr
    (List.mem_map.mpr ⟨r,Finset.mem_toList.mpr hr,rfl⟩)
  obtain ⟨w,hw,he⟩ := List.mem_map.mp mem
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
  exact ⟨e i,by dsimp only; rw [Equiv.symm_apply_apply];exact (congrArg (fun w : Slice E => w.val x) hi).trans he⟩

end
end StructureCompetition.ProjectionAxis
