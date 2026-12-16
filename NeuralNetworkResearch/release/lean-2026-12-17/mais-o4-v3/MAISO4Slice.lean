import MAISSparseUniform
import Mathlib.MeasureTheory.Integral.Average

/-! Two measure-theoretic tools for the actual sparse-uniform product.
Freshly resampling a single coordinate leaves the law unchanged; each
continuous row thus has some frozen slice costing at most its mean.
Zero continuous nonnegative risk forces vanishing throughout the open cube. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform
variable {n m : ℕ} {S c : ℝ}

abbrev X (m : ℕ) := Fin m → ℝ


theorem good_slice (hS : 0 ≤ S) (hu : S ≤ 1) (i : Fin m)
    {f : X m → ℝ} (hf : Continuous f) :
    ∃ t : ℝ, (∫ x, f (Function.update x i t) ∂inputLaw m S) ≤ ∫ x, f x ∂inputLaw m S := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    letI := coordinateLaw_probability hS hu
    letI := inputLaw_probability m hS hu
    let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm
    have hp : MeasurePreserving eqv ((coordinateLaw S).prod (inputLaw m S))
        (inputLaw (m+1) S) :=
      (measurePreserving_piFinSuccAbove (fun _ => coordinateLaw S) i).symm _
    have hi : Integrable (fun z => f (eqv z)) ((coordinateLaw S).prod (inputLaw m S)) :=
      (hp.integrable_comp_emb eqv.measurableEmbedding).2 (input_integrable hS hu hf)
    obtain ⟨t,ht⟩ := exists_le_integral hi.integral_prod_left
    refine ⟨t,?_⟩
    have hc : Continuous (fun x : X (m+1) => f (Function.update x i t)) :=
      hf.comp (continuous_id.update i continuous_const)
    have he : (∫ x, f x ∂inputLaw (m+1) S) =
        ∫ t, ∫ y, f (Fin.insertNth i t y) ∂inputLaw m S ∂coordinateLaw S :=
      (hp.integral_comp' f).symm.trans (integral_prod _ hi)
    rw [integral_split_coord hS hu i hc,he]
    simp [Fin.update_insertNth]
    exact ht

def inside (m : ℕ) := (Set.univ : Set (Fin m)).pi fun _ => Ioo (0:ℝ) 1
def closedBox (m : ℕ) := (Set.univ : Set (Fin m)).pi fun _ => Icc (0:ℝ) 1

theorem dense_law (m : ℕ) : inputLaw m 0 = volume.restrict (closedBox m) := by
  rw [volume_pi,closedBox,Measure.restrict_pi_pi]
  simp [inputLaw,coordinateLaw]

theorem vanishing (hS : 0 ≤ S) (hu : S < 1) {f : X m → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (he : (∫ x, f x ∂inputLaw m S) = 0) :
    ∀ x ∈ inside m, f x = 0 := by
  have h := all_active_integral_le hS hu.le hf hn
  have hz : (∫ x, f x ∂inputLaw m 0) = 0 := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ (pow_pos (sub_pos.mpr hu) m))
      (integral_nonneg hn)
    rw [mul_zero]; exact h.trans he.le
  have ha : f =ᵐ[inputLaw m 0] (fun _ => 0) :=
    (integral_eq_zero_iff_of_nonneg hn (input_integrable le_rfl zero_le_one hf)).mp hz
  rw [dense_law] at ha
  have hs : inside m ⊆ closedBox m := fun x hx j hj =>
    Ioo_subset_Icc_self (hx j hj)
  have ho : IsOpen (inside m) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hs ha) ho
    hf.continuousOn continuous_const.continuousOn

#print axioms good_slice
#print axioms vanishing

end
end MAIS.O4.Rank
