module

public import StructureCompetition.ProjectionAxis.Sort

/-! Base tests for collisions and for membership on each wall and at each midpoint. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Polynomial RealProjection SemiGeometry ProjectionBands Triangulation Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {I : Type} [Fintype I] {n : ℕ}

def Mid (r s : Slice E) (x : E) := (r.val x+s.val x)/2

theorem collisions (r s : Slice E) : Semi (fun x => r.val x = s.val x) :=
  (r.graph.and s.graph).exists_real.congr (by intro; simp [eq_comm])

theorem mid_test (r s : Slice E) {A : Set (E × ℝ)} (h : Semi (fun z => z ∈ A)) :
    Semi (fun x => (x,Mid r s x) ∈ A) := by
  have px : PMap (fun z : (E × ℝ) × ℝ => z.1.1) := PMap.fst.comp PMap.fst
  have pa : IsPoly (fun z : (E × ℝ) × ℝ => z.1.2) := (PMap.snd.comp PMap.fst).scalar
  have pb : IsPoly (fun z : (E × ℝ) × ℝ => z.2) := PMap.snd.scalar
  have pm : IsPoly (fun z : (E × ℝ) × ℝ => (z.1.2+z.2)/2) := by
    simp only [div_eq_mul_inv]
    exact (pa.add pb).mul (.const _)
  have part := ((s.graph.preimage (px.prod pb.as_map)).and
    (h.preimage (px.prod pm.as_map))).exists_real
  exact (r.graph.and part).exists_real.congr (by intro; simp [Mid])

def collisionSet (w : Fin (n+1) → Slice E) (ij : Fin (n+1) × Fin (n+1)) :=
  {x | (w ij.1).val x = (w ij.2).val x}

def midSet (A : I → Set (E × ℝ)) (w : Fin (n+1) → Slice E)
    (ij : I × Fin (n+1) × Fin (n+1)) :=
  {x | (x,Mid (w ij.2.1) (w ij.2.2) x) ∈ A ij.1}

def baseTests (A : I → Set (E × ℝ)) (w : Fin (n+1) → Slice E) : Finset (Set E) :=
  Finset.univ.image (collisionSet w) ∪ Finset.univ.image (midSet A w)

variable {A : I → Set (E × ℝ)} {w : Fin (n+1) → Slice E} {x y : E}

theorem baseTests_semi (hs : ∀ i, Semi (fun z => z ∈ A i)) (s : Set E)
    (h : s ∈ baseTests A w) : Semi (fun x => x ∈ s) := by
  rcases Finset.mem_union.mp h with e|e
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp e
    exact collisions (w i) (w j)
  obtain ⟨⟨i,j,k⟩,_,rfl⟩ := Finset.mem_image.mp e
  exact mid_test (w j) (w k) (hs i)

theorem same_collision (h : SameTests (baseTests A w) x y) (i j : Fin (n+1)) :
    (w i).val x = (w j).val x ↔ (w i).val y = (w j).val y :=
  h (collisionSet w (i,j)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem same_mid (h : SameTests (baseTests A w) x y) (i : I) (j k : Fin (n+1)) :
    (x,Mid (w j) (w k) x) ∈ A i ↔ (y,Mid (w j) (w k) y) ∈ A i :=
  h (midSet A w (i,j,k)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem same_wall (h : SameTests (baseTests A w) x y) (i : I) (j : Fin (n+1)) :
    (x,(w j).val x) ∈ A i ↔ (y,(w j).val y) ∈ A i := by
  have eq (a : ℝ) : (a+a)/2 = a := by ring
  simpa only [Mid,eq] using same_mid h i j j

end
end StructureCompetition.ProjectionAxis
