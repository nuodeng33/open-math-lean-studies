module

public import Fourteen.AffineChart
public import Fourteen.ThirteenRepair

/-! # The 13-point affine repair over every real subfield -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Thirteen
open Fourteen

namespace AffineRepair

abbrev height := AffineChart.height
abbrev undo := AffineChart.undo

private lemma den_pos : ∀ i, 0 < AffineChart.den (Thirteen.Repair.columns i) := by decide

lemma height_pos (i : Fin 13) : 0 < height (Thirteen.Repair.p i) :=
  AffineChart.height_pos _ (den_pos i)

def point (i : Fin 13) : Point := AffineChart.normalize (Thirteen.Repair.p i)

lemma point_mem (K : Subfield ℝ) (i k) : point i k ∈ K :=
  AffineChart.normalize_mem K _ (Thirteen.Repair.point_mem K i) k

def form (f : Fin 21) : Form := (Thirteen.Repair.L f).comp undo

lemma eval (f : Fin 21) (i : Fin 13) :
    form f (hom (point i)) =
      (height (Thirteen.Repair.p i))⁻¹ * Thirteen.Repair.L f (Thirteen.Repair.p i) :=
  AffineChart.eval _ _ (height_pos i)

lemma other (f : Fin 21) (hf : f ≠ 3) (i : Fin 13) :
    if Thirteen.onFace f i then form f (hom (point i)) = 0 else 0 < form f (hom (point i)) :=
  AffineChart.keep (height_pos i) (Thirteen.Repair.other f hf i)

end AffineRepair

/-- Every unchanged row is realized in one common affine chart. -/
theorem affine_repair : ∃ (p : Fin 13 → Point) (L : Fin 21 → Form),
    (∀ (K : Subfield ℝ) i k, p i k ∈ K) ∧
    (∀ f, f ≠ 3 → ∀ i,
      if Thirteen.onFace f i then L f (hom (p i)) = 0 else 0 < L f (hom (p i))) :=
  ⟨AffineRepair.point, AffineRepair.form, AffineRepair.point_mem, AffineRepair.other⟩

end Thirteen
