module

public import Fourteen.AffineChart
public import Fourteen.Repair

/-! # The 14-point affine repair over every real subfield -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

namespace AffineRepair

abbrev height := AffineChart.height
abbrev undo := AffineChart.undo

private lemma den_pos : ∀ i, 0 < AffineChart.den (Repair.columns i) := by decide

lemma height_pos (i : Fin 14) : 0 < height (Repair.p i) :=
  AffineChart.height_pos _ (den_pos i)

def point (i : Fin 14) : Point := AffineChart.normalize (Repair.p i)

lemma point_mem (K : Subfield ℝ) (i k) : point i k ∈ K :=
  AffineChart.normalize_mem K _ (Repair.point_mem K i) k

def form (f : Fin 20) : Form := (Repair.L f).comp undo

lemma eval (f : Fin 20) (i : Fin 14) :
    form f (hom (point i)) = (height (Repair.p i))⁻¹ * Repair.L f (Repair.p i) :=
  AffineChart.eval _ _ (height_pos i)

lemma other (f : Fin 20) (hf : f ≠ 16) (i : Fin 14) :
    if onFace f i then form f (hom (point i)) = 0 else 0 < form f (hom (point i)) :=
  AffineChart.keep (height_pos i) (Repair.other f hf i)

end AffineRepair

/-- Every unchanged row is realized in one common affine chart. -/
theorem affine_repair : ∃ (p : Fin 14 → Point) (L : Fin 20 → Form),
    (∀ (K : Subfield ℝ) i k, p i k ∈ K) ∧
    (∀ f, f ≠ 16 → ∀ i,
      if onFace f i then L f (hom (p i)) = 0 else 0 < L f (hom (p i))) :=
  ⟨AffineRepair.point, AffineRepair.form, AffineRepair.point_mem, AffineRepair.other⟩

end Fourteen
