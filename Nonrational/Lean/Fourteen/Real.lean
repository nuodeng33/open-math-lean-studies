module

public import Fourteen.Golden

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen
open Fourteen.Construction

private def rays : Fin 14 → Fin 5 → Coeff :=
  ![![(1,0), (1,0), (0,1), (1,0), (-2,1)],
    ![(0,1), (1,0), (1,0), (0,0), (-2,0)],
    ![(1,0), (0,0), (0,0), (0,1), (0,0)],
    ![(3,1), (2,2), (0,2), (2,0), (-3,1)],
    ![(4,5), (2,0), (0,0), (2,0), (0,7)],
    ![(0,1), (0,1), (0,1), (1,0), (-1,-1)],
    ![(1,0), (0,1), (0,0), (0,0), (0,0)],
    ![(1,0), (0,0), (0,1), (0,0), (0,0)],
    ![(3,4), (2,0), (2,-2), (2,2), (-1,2)],
    ![(1,1), (0,0), (0,0), (1,0), (-1,1)],
    ![(1,1), (0,1), (0,0), (0,0), (0,-1)],
    ![(1,0), (0,0), (0,0), (0,0), (1,0)],
    ![(1,0), (0,0), (0,0), (0,0), (0,0)],
    ![(2,1), (0,0), (-1,2), (2,0), (-2,2)]]

private def normals : Fin 20 → Fin 5 → Coeff :=
  ![![(1,0), (-1,0), (-1,-1), (-1,1), (-1,0)],
    ![(1,0), (-1,-1), (3,0), (2,-3), (1,0)],
    ![(1,1), (1,-3), (-2,-1), (1,-3), (0,-2)],
    ![(0,2), (-1,-1), (2,3), (-2,0), (0,0)],
    ![(3,-1), (-4,3), (5,0), (-2,-3), (-1,1)],
    ![(0,1), (0,-1), (1,1), (-1,0), (0,0)],
    ![(2,2), (-3,-1), (0,3), (-6,4), (-2,0)],
    ![(0,1), (-1,0), (2,2), (-2,2), (0,1)],
    ![(1,0), (-1,1), (-1,-1), (-1,0), (-1,0)],
    ![(1,0), (-1,-1), (-1,0), (-1,2), (-1,0)],
    ![(0,0), (2,0), (0,0), (1,-1), (1,0)],
    ![(0,0), (1,0), (1,0), (1,-1), (1,0)],
    ![(0,0), (0,0), (0,0), (1,0), (0,0)],
    ![(2,-2), (0,-2), (3,0), (0,-2), (0,0)],
    ![(7,-7), (0,-7), (10,1), (0,-7), (-1,1)],
    ![(0,0), (0,0), (1,0), (0,0), (0,0)],
    ![(1,0), (-1,2), (0,-1), (-1,-1), (-1,0)],
    ![(0,0), (1,0), (0,0), (0,0), (0,0)],
    ![(1,1), (-2,-1), (2,5), (-6,6), (-1,1)],
    ![(2,0), (-1,3), (-2,-2), (-3,0), (-2,0)]]

private lemma denominators : ∀ i, pos (rays i 0) = true := by decide

set_option maxHeartbeats 2000000 in
private lemma certified : ∀ f i, good rays normals onFace f i = true := by decide

private lemma realization : Pattern (hom ∘ point rays) (form normals) :=
  checked rays normals onFace denominators certified

theorem field_pairing (K : Subfield ℝ) (hk : Real.sqrt 5 ∈ K) :
    ∃ p L, Pattern p L ∧ ∀ f i, L f (p i) ∈ K :=
  ⟨hom ∘ point rays, form normals, realization, eval_mem rays normals denominators K hk⟩

theorem field_model :
    ∃ (p : Fin 14 → Point) (L : Fin 20 → Form), Pattern (hom ∘ p) L ∧
      ∀ (K : Subfield ℝ), Real.sqrt 5 ∈ K → ∀ i k, p i k ∈ K :=
  ⟨point rays, form normals, realization, fun _ hk => coord_mem rays hk⟩

theorem real_model : ∃ (p : Fin 14 → Point) (L : Fin 20 → Form), Pattern (hom ∘ p) L :=
  ⟨point rays, form normals, realization⟩

end Fourteen
