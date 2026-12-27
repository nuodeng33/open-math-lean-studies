module

public import Fourteen.RationalBase
public import Fourteen.Anchors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A realization-field invariant of the incidence table

The columns D, E, Z, U, V form a basis by triangularity. Forms 17 and 15 isolate
its D and E coordinates respectively. Their values at X and Y give a ratio in every
subfield containing the vertex coordinates, even for forms defined over the reals.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

def columns : Fin 5 → Fin 14 := ![6, 7, 2, 11, 12]
def tests : Fin 5 → Fin 20 := ![17, 15, 12, 10, 16]

private lemma triangular :
    ∀ i j, i ≤ j → onFace (tests i) (columns j) = decide (i < j) := by
  decide

private lemma tested :
    ∀ i j, i ≤ j → needed (tests i) (columns j) = true := by decide

theorem selected_independent {V : Type} [AddCommGroup V] [Module ℝ V]
    {p : Fin 14 → V} {L : Fin 20 → (V →ₗ[ℝ] ℝ)}
    (h : Anchors p L) : LinearIndependent ℝ (p ∘ columns) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hs : ∑ j, c j * L (tests i) (p (columns j)) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero, Function.comp_apply] using
        congrArg (L (tests i)) hc
    have hz (j : Fin 5) (_ : j ∈ Finset.univ) (hne : j ≠ i) :
        c j * L (tests i) (p (columns j)) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j hlt, zero_mul]
      · have hzero : L (tests i) (p (columns j)) = 0 := by
          simpa only [triangular i j hgt.le, decide_eq_true hgt, ite_true] using
            h (tests i) (columns j) (tested i j hgt.le)
        rw [hzero, mul_zero]
    rw [Finset.sum_eq_single i hz (by simp)] at hs
    have hp : 0 < L (tests i) (p (columns i)) := by
      simpa [triangular i i le_rfl] using h (tests i) (columns i) (tested i i le_rfl)
    exact (mul_eq_zero.mp hs).resolve_right hp.ne'

theorem Anchors.ratio_mem (K : Subfield ℝ) (p : Fin 14 → Vec) (L : Fin 20 → Form)
    (h : Anchors p L) (hr : ∀ i k, p i k ∈ K) :
    (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0) ∈ K := by
  have ex (i : Fin 14) : ∃ c : Fin 5 → ℝ, (∀ j, c j ∈ K) ∧ ∑ j, c j • p (columns j) = p i :=
    subfield_expansion K (selected_independent (p := p) (L := L) h) (fun j ↦ hr (columns j)) (hr i)
  choose c hmem hc using ex
  have isolate (f : Fin 20) (hn : ∀ k, needed f (columns k) = true)
      (j : Fin 5) (hz : ∀ k, k ≠ j → onFace f (columns k) = true)
      (i : Fin 14) : L f (p i) = c i j * L f (p (columns j)) := by
    have hs : ∑ k, c i k * L f (p (columns k)) = L f (p i) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (L f) (hc i)
    rw [← hs]
    refine Finset.sum_eq_single j (fun k _ hne ↦ ?_) (by simp)
    have he : L f (p (columns k)) = 0 := by
      simpa only [hz k hne, ite_true] using h f (columns k) (hn k)
    rw [he, mul_zero]
  have hd := isolate 17 (by decide) 0 (by decide)
  have he := isolate 15 (by decide) 1 (by decide)
  have hd0 : L 17 (p 0) ≠ 0 := by
    have hp : 0 < L 17 (p 0) := by
      simpa only [show onFace 17 0 = false by decide, Bool.false_eq_true, ite_false] using h 17 0 (by decide)
    exact hp.ne'
  have he1 : L 15 (p 1) ≠ 0 := by
    have hp : 0 < L 15 (p 1) := by
      simpa only [show onFace 15 1 = false by decide, Bool.false_eq_true, ite_false] using h 15 1 (by decide)
    exact hp.ne'
  rw [hd 0] at hd0
  rw [he 1] at he1
  obtain ⟨h00, hD⟩ := mul_ne_zero_iff.mp hd0
  obtain ⟨h11, hE⟩ := mul_ne_zero_iff.mp he1
  have heq : (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0) =
      c 1 0 / c 1 1 * c 0 1 / c 0 0 := by
    rw [hd 1, he 1, he 0, hd 0]
    field_simp
  rw [heq]
  exact K.div_mem (K.mul_mem (K.div_mem (hmem 1 0) (hmem 1 1)) (hmem 0 1)) (hmem 0 0)

theorem ratio_mem (K : Subfield ℝ) (p : Fin 14 → Vec) (L : Fin 20 → Form)
    (h : Pattern p L) (hr : ∀ i k, p i k ∈ K) :
    (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0) ∈ K :=
  Anchors.ratio_mem K p L h.anchors hr

theorem rat_ratio (p : Fin 14 → Vec) (L : Fin 20 → Form) (h : Pattern p L) (hr : RatVec p) :
    ∃ t : ℚ, (t : ℝ) = (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0) :=
  ratio_mem (algebraMap ℚ ℝ).fieldRange p L h hr

end Fourteen
