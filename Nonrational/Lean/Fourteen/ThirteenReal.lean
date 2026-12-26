module

public import Fourteen.Golden
public import Fourteen.ThirteenBasic

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Thirteen
open Fourteen Fourteen.Construction

private def rays : Fin 13 → Fin 5 → Coeff :=
  ![![(0,3), (1,0), (0,1), (1,0), (0,1)],
    ![(0,5), (1,0), (1,0), (0,0), (2,0)],
    ![(1,0), (0,0), (0,0), (0,1), (0,0)],
    ![(1,4), (1,1), (0,1), (1,0), (0,2)],
    ![(1,1), (1,-1), (0,0), (1,-1), (0,0)],
    ![(6,-2), (1,1), (1,1), (2,2), (1,0)],
    ![(1,3), (0,1), (0,0), (0,0), (0,3)],
    ![(1,1), (0,0), (0,1), (0,0), (0,1)],
    ![(1,6), (0,2), (-2,4), (0,4), (0,0)],
    ![(1,3), (0,0), (0,0), (0,1), (0,4)],
    ![(1,0), (0,0), (0,0), (0,0), (0,0)],
    ![(1,0), (0,0), (0,0), (0,0), (1,0)],
    ![(2,5), (0,0), (1,0), (4,0), (0,0)]]

private def normals : Fin 21 → Fin 5 → Coeff :=
  ![![(0,0), (1,0), (0,0), (0,0), (0,0)],
    ![(0,0), (0,0), (1,0), (0,0), (0,0)],
    ![(0,0), (0,0), (0,0), (1,0), (0,0)],
    ![(0,0), (0,0), (0,0), (0,0), (1,0)],
    ![(-2,10), (-5,-10), (23,-2), (-9,4), (1,-6)],
    ![(0,0), (2,-4), (-4,0), (1,0), (4,0)],
    ![(34,17), (51,-9), (-53,-35), (-25,-21), (-32,-16)],
    ![(0,2), (-5,1), (3,1), (1,-3), (3,-3)],
    ![(0,1), (-1,0), (1,0), (-1,1), (0,-1)],
    ![(0,0), (0,-1), (-1,-1), (0,1), (1,1)],
    ![(0,0), (-1,0), (-1,0), (1,0), (1,0)],
    ![(2,1), (-3,-2), (2,-1), (2,-3), (-2,-1)],
    ![(2,1), (2,-3), (-3,-4), (-2,2), (-2,1)],
    ![(1,1), (-1,2), (-2,0), (-1,0), (-1,-1)],
    ![(0,4), (-4,-1), (9,-1), (-4,0), (0,-3)],
    ![(4,2), (-7,2), (6,2), (-6,-4), (-3,5)],
    ![(4,4), (-9,8), (4,8), (-8,-4), (-3,-3)],
    ![(0,0), (-3,0), (1,0), (3,0), (1,0)],
    ![(1,1), (-1,3), (-2,-1), (-1,0), (-1,-1)],
    ![(4,-4), (-3,-1), (1,10), (0,-4), (-3,3)],
    ![(6,-6), (-6,0), (3,15), (0,-6), (-4,4)]]

private lemma denominators : ∀ i, pos (rays i 0) = true := by decide

set_option maxHeartbeats 2000000 in
private lemma certified : ∀ f i, good rays normals onFace f i = true := by decide

private lemma realization : Pattern (hom ∘ point rays) (form normals) :=
  checked rays normals onFace denominators certified

theorem field_pairing (K : Subfield ℝ) (hk : Real.sqrt 5 ∈ K) :
    ∃ p L, Pattern p L ∧ ∀ f i, L f (p i) ∈ K :=
  ⟨hom ∘ point rays, form normals, realization, eval_mem rays normals denominators K hk⟩

theorem field_model :
    ∃ (p : Fin 13 → Point) (L : Fin 21 → Form), Pattern (hom ∘ p) L ∧
      ∀ (K : Subfield ℝ), Real.sqrt 5 ∈ K → ∀ i k, p i k ∈ K :=
  ⟨point rays, form normals, realization, fun _ hk => coord_mem rays hk⟩

theorem real_model : ∃ (p : Fin 13 → Point) (L : Fin 21 → Form), Pattern (hom ∘ p) L :=
  ⟨point rays, form normals, realization⟩

end Thirteen
