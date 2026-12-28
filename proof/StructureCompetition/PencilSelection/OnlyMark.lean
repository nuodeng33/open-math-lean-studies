module

public import StructureCompetition.PencilSelection.ReferenceReadings

/-!
# A unique finite product position and no product at infinity

ONE-DIRECTION.md §§2–3 and PENCIL-SELECTION.md §3. Read the fixed
pencil through the moving-table coordinates at its constant sequence.
The ten-point identity excludes every nonzero finite parameter.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {s t : ℝ} {p : ℝ[X]}

theorem Scans.distinct (z : InBox)
    {l : Observers} (h : Scans (seedPrefix z.val) (reference (seedPrefix z.val)) l) :
    DistinctReadings (observingGauge (seedPrefix z.val) (reference (seedPrefix z.val)) l)
      (observe l (seedA z.val)) (observe l (seedG z.val)) := by
  rw [h.base_gauge,h.head z,h.lower z]
  exact seed_distinct z

theorem normalized_only (z : InBox) :
    (∀ t : ℝ, oneProduct (seedPrefix z.val).V (seedA z.val+C t*seedG z.val) ↔ t = 0) ∧
      ¬oneProduct (seedPrefix z.val).V (seedG z.val) := by
  obtain ⟨_,l,h⟩ := (reference_along (seedPrefix z.val)).observers (seed_residue z.property).ne
  have ht := h.limit.distinct z
  have ho := mark_product _ (seedA_mark z.val)
  have ha : oneProduct (seedPrefix z.val).V (seedA z.val) := by simpa using ho
  constructor
  · intro t
    refine ⟨fun hw => h.limit.unique_mark ht (by rwa [reference_v]) (by rwa [reference_v]),?_⟩
    rintro rfl
    exact ho
  intro hg
  exact ht.atInfinity (h.limit.pass (p := seedG z.val) (by rwa [reference_v])).1

theorem scaledPrefix_back (hs : s ≠ 0) (P : Prefix) :
    scaledPrefix s⁻¹ (scaledPrefix s P) = P := by
  cases P
  dsimp only [scaledPrefix]
  congr 1 <;> field_simp

theorem dilate_back (hs : s ≠ 0) (n : ℕ) (p : ℝ[X]) :
    dilate s⁻¹ n (dilate s n p) = p := by
  ext i
  rw [dilate_coeff_raw,dilate_coeff_raw,inv_inv,inv_pow,inv_pow]
  field_simp

theorem oneProduct.scale (h : oneProduct P.V p) (hs : s ≠ 0) :
    oneProduct (scaledPrefix s P).V (dilate s 24 p) := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  refine ⟨_,scaled_V hs P le_rfl _ hx,_,scaled_V hs P le_rfl _ hy,?_⟩
  have hh := scaled_V hs P (by decide : 12 ≤ 24) _ he
  rw [dilate_sub,show 24=12+12 from rfl,dilate_mul] at hh
  exact hh

theorem oneProduct.constant (h : oneProduct P.V p) (a : ℝ) :
    oneProduct P.V (C a*p) := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  exact ⟨_,mul_C_mem a hx,y,hy,by rw [mul_assoc,← mul_sub];exact mul_C_mem a he⟩

theorem normalized_scale (z : InBox) (hs : s ≠ 0)
    (h : oneProduct (scaledPrefix s (seedPrefix z.val)).V
      (dilate s 24 (seedA z.val)+C t*dilate s 20 (seedG z.val))) : t=0 := by
  have ht := h.scale (inv_ne_zero hs)
  rw [scaledPrefix_back hs,dilate_add,dilate_offset (by decide : 20 ≤ 24),
    dilate_back hs,dilate_back hs] at ht
  exact (mul_eq_zero.mp (((normalized_only z).1 _).mp ht)).resolve_left
    (pow_ne_zero _ (inv_ne_zero hs))

end
end StructureCompetition.PencilSelection
