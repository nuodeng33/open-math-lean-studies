module

public import RA18.SparseSaturatedRows
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selecting deletions by interpolation along the contact kernel. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Saturated
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {U : Frame r m} {w : ι → ℝ} {I : Finset ι}

def credit (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (L : Finset ι) (x : Fin r → ℝ) :=
  ∑ i ∈ L, w i / (1-w i) * ((A *ᵥ x) i)^2

def head (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι) (x : Fin r → ℝ) :=
  ∑ i ∈ I, (1-w i) * ((A *ᵥ x) i)^2

omit [Fintype ι] in
theorem gains {L : Finset ι} {x y : Fin r → ℝ} (hw : ∀ i, w i < 1)
    (hl : L ⊆ I) (he : ∀ i ∈ L, (A *ᵥ y) i = w i / (1-w i) * (A *ᵥ x) i) :
    (∑ i ∈ L, ((A *ᵥ x) i)^2) + credit A w L x ≤ head A w I (x+y) := by
  unfold credit head
  rw [← sum_add_distrib]
  refine le_trans (b := ∑ i ∈ L, (1-w i) * ((A *ᵥ (x+y)) i)^2) ?_
    (sum_le_sum_of_subset_of_nonneg hl (fun i _ _ =>
      mul_nonneg (sub_nonneg.mpr (hw i).le) (sq_nonneg _)))
  refine le_of_eq (sum_congr rfl fun i h => ?_)
  rw [mulVec_add,Pi.add_apply,he i h]
  have hh := sub_pos.mpr (hw i)
  field_simp
  ring

theorem inside (hm : Weighted m) (hi : Function.Injective (cut A I * U).mulVec)
    (hz : ∀ y, gap A w I (U *ᵥ y) = 0)
    (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < 1) (hp : 0 < ∑ i ∈ I, w i) :
    ∃ L ⊆ I, L.card = m ∧ ∀ x : Fin r → ℝ, ∃ y : Fin r → ℝ, gap A w I y = 0 ∧
      head A w I y ≤ (∑ i ∈ I, w i) * credit A w L x ∧
      (∑ i ∈ L, ((A *ᵥ x) i)^2) + credit A w L x ≤ head A w I (x+y) := by
  let f i := (1-w i)/w i
  have hf (i) : 0 < f i := div_pos (sub_pos.mpr (ht i)) (hw i)
  let B := scaled (A*U) f
  have hB : Function.Injective (cut B I).mulVec :=
    scaled_full hi (w := fun i : I => f i.val) (fun i => hf i.val)
  obtain ⟨L,hL,hc,hs,h⟩ := choose hm B hB hw hp
  refine ⟨L,hL,hc,fun x => ?_⟩
  obtain ⟨z,hz'⟩ := hs (fun i => Real.sqrt (f i.val) *
    (w i.val / (1-w i.val) * (A *ᵥ x) i.val))
  refine ⟨U *ᵥ z,hz z,?_⟩
  have he (i) (hi : i ∈ L) : (A *ᵥ (U *ᵥ z)) i = w i / (1-w i) * (A *ᵥ x) i := by
    have hu : (B *ᵥ z) i = Real.sqrt (f i) * (w i / (1-w i) * (A *ᵥ x) i) :=
      congrFun hz' ⟨i,hi⟩
    dsimp only [B] at hu
    rw [scaled_apply,← mulVec_mulVec] at hu
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hf i)).ne' hu
  refine ⟨?_,gains ht hL he⟩
  have h₁ : head A w I (U *ᵥ z) = ∑ i ∈ I, w i * ((B *ᵥ z) i)^2 := by
    refine sum_congr rfl fun i _ => ?_
    dsimp only [B]
    rw [scaled_apply,← mulVec_mulVec,mul_pow,Real.sq_sqrt (hf i).le]
    dsimp only [f]
    have hh := hw i
    field_simp
  have h₂ : credit A w L x = ∑ i ∈ L, ((B *ᵥ z) i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    dsimp only [B]
    rw [scaled_apply,← mulVec_mulVec,he i hi,mul_pow,Real.sq_sqrt (hf i).le]
    dsimp only [f]
    have hh := hw i
    have hn := sub_pos.mpr (ht i)
    field_simp
  rw [h₁,h₂]
  exact h z

end RA18.Weight.Saturated
