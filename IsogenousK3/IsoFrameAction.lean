import IsoFrameBridge
import IsoMukaiPeriod
import Mathlib.LinearAlgebra.Determinant

noncomputable section

namespace IsoFrame.Bridge

open Matrix
open IsoMukai (h iota divH pair)

abbrev Orth := Matrix (Fin 21) (Fin 21) ℂ
abbrev V := IsoInvariant.V ℂ
abbrev W := IsoInvariant.X ℂ

/-- An orientation-preserving isometry of the marked space fixing its polarization. -/
def Rotation (s d : ℂ) (A : Module.End ℂ LC) : Prop :=
  A.det = 1 ∧ A (h s d) = h s d ∧
    ∀ x y, pair pairC (A x) (A y) = pair pairC x y

/-- Intertwining is imposed only on the primitive part. -/
def Compatible (s d : ℂ) (A B : Module.End ℂ LC) : Prop :=
  ∀ x, divH s d x = 0 → B (iota s d x) = iota s d (A x)

theorem coords_h (s d : ℂ) :
    coords s d (h s d) = (2 * s^2 * d, 0) := by
  simp [coords, project, h, divH]
  ring

theorem coords_fst (s d : ℂ) (x : LC) : (coords s d x).1 = divH s d x := rfl

/-- The Hodge isometry t ↦ s t' and identity on R acts as identity in primitive coordinates. -/
theorem coords_iota (s d : ℂ) (hs : s ≠ 0) (x : LC) (hx : divH s d x = 0) :
    coords 1 d (iota s d x) = coords s d x := by
  have hx' : x.2.1 = -(x.1 * s^2 * d) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hx)
  have he : project 1 d (iota s d x) = project s d x := by
    simp only [project, divH, iota, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff, hx']
    exact ⟨by ring, by field_simp, trivial⟩
  rw [coords, coords, he]

theorem rotation_line {s d : ℂ} {A : Module.End ℂ LC} (hA : Rotation s d A) (x : LC) :
    divH s d (A x) = divH s d x := by
  simpa only [hA.2.1, IsoMukai.pair_h] using hA.2.2 x (h s d)

def standardAction (g : Orth) : Module.End ℂ W :=
  LinearMap.prodMap LinearMap.id g.mulVecLin

theorem standardAction_apply (g : Orth) (z : W) :
    standardAction g z = IsoInvariant.act g z := rfl

theorem standardAction_det (g : Orth) : (standardAction g).det = g.det := by
  rw [standardAction, LinearMap.det_prodMap, Matrix.det_mulVecLin, LinearMap.det_id, one_mul]

/-- Transfer an action on the standard space back to H² in the marked basis. -/
def rotate (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) (g : Orth) : Module.End ℂ LC :=
  (coordsEquiv s d hs hd).symm.conj (standardAction g)

theorem rotate_det (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) (g : Orth) :
    (rotate s d hs hd g).det = g.det := by
  unfold rotate
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, standardAction_det]

theorem rotate_coords (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) (g : Orth) (x : LC) :
    coords s d (rotate s d hs hd g x) = IsoInvariant.act g (coords s d x) := by
  change coordsEquiv s d hs hd ((coordsEquiv s d hs hd).symm
    (standardAction g (coordsEquiv s d hs hd x))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem rotate_line (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) (g : Orth) (x : LC) :
    divH s d (rotate s d hs hd g x) = divH s d x :=
  congrArg Prod.fst (rotate_coords s d hs hd g x)

theorem rotate_h (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) (g : Orth) :
    rotate s d hs hd g (h s d) = h s d := by
  apply (coordsEquiv s d hs hd).injective
  rw [coordsEquiv_apply, coordsEquiv_apply, rotate_coords, coords_h]
  simp [IsoInvariant.act]

theorem rotate_rotation (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0)
    (g : Orth) (hdet : g.det = 1)
    (hg : ∀ x y : V, (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = x ⬝ᵥ y) :
    Rotation s d (rotate s d hs hd g) := by
  refine ⟨(rotate_det s d hs hd g).trans hdet, rotate_h s d hs hd g, ?_⟩
  intro x y
  rw [← pair_coords s d hs hd, ← pair_coords s d hs hd x y,
    rotate_coords, rotate_coords]
  simp only [IsoInvariant.pair, IsoInvariant.act, hg]

theorem rotate_compatible (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0) (g : Orth) :
    Compatible s d (rotate s d hs hd g) (rotate 1 d one_ne_zero hd g) := by
  intro x hx
  apply (coordsEquiv 1 d one_ne_zero hd).injective
  have hax := (rotate_line s d hs hd g x).trans hx
  rw [coordsEquiv_apply, coordsEquiv_apply, rotate_coords, coords_iota s d hs x hx,
    coords_iota s d hs _ hax, rotate_coords]

end IsoFrame.Bridge
