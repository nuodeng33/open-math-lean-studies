module

public import RA18.WeightModel
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-! A sum of rowwise lower bounds on the squared relative coordinate
cannot exceed the rank. The input vector used to certify one coordinate
need not work for any other coordinate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Positive
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s : ℕ}

private theorem orthogonal_image (B : Matrix κ ι ℝ)
    (hs : s = Module.finrank ℝ B.mulVecLin.range) :
    ∃ U : Matrix κ (Fin s) ℝ, (∀ y, sq (U *ᵥ y) = sq y) ∧
      ∀ x, ∃ y, B *ᵥ x = U *ᵥ y := by
  let W := B.mulVecLin.range
  let hdim : Module.finrank ℝ (Fin s → ℝ) = Module.finrank ℝ W := by
    rw [Module.finrank_pi,Fintype.card_fin];exact hs
  let e := LinearEquiv.ofFinrankEq (Fin s → ℝ) W hdim
  let f := W.subtype.comp e.toLinearMap
  let C := LinearMap.toMatrix' f
  let σ := Fintype.equivFin κ
  let A := C.submatrix σ.symm id
  have hi : Function.Injective A.mulVec := by
    intro x y h
    have he : C *ᵥ x = C *ᵥ y := by
      funext i
      obtain ⟨j,rfl⟩ := σ.symm.surjective i
      exact congrFun h j
    rw [show C = LinearMap.toMatrix' f from rfl,LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec] at he
    exact e.injective (Subtype.ext he)
  obtain ⟨V,hV,D,hD,_⟩ := whiten A hi
  let U := V.submatrix σ id
  refine ⟨U,fun y => ?_,fun x => ?_⟩
  · exact (Fintype.sum_equiv σ (fun i => ((U *ᵥ y) i)^2)
      (fun i => ((V *ᵥ y) i)^2) (fun _ => rfl)).trans (isometry_sq hV y)
  obtain ⟨z,hz⟩ := e.surjective ⟨B *ᵥ x,⟨x,rfl⟩⟩
  have he : C *ᵥ z = B *ᵥ x := by
    rw [show C = LinearMap.toMatrix' f from rfl,LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val hz
  refine ⟨D *ᵥ z,?_⟩
  rw [← he]
  funext i
  obtain ⟨j,rfl⟩ := σ.symm.surjective i
  have hu : (U *ᵥ (D *ᵥ z)) (σ.symm j) = (V *ᵥ (D *ᵥ z)) j := by
    change (V *ᵥ (D *ᵥ z)) (σ (σ.symm j)) = _
    rw [σ.apply_symm_apply]
  rw [hu,mulVec_mulVec,← hD]
  rfl

private theorem sum_rows {U : Matrix κ (Fin s) ℝ}
    (hu : ∀ y, sq (U *ᵥ y) = sq y) : ∑ i, sq (U i) = (s:ℝ) := by
  have hi (i : Fin s) : ∑ j, (U j i)^2 = 1 := by
    simpa [sq,mulVec_single_one,Pi.single_apply] using hu (Pi.single i 1)
  simp only [sq]
  rw [sum_comm]
  simp [hi]

theorem leverage (B : Matrix κ ι ℝ) (f : κ → ℝ)
    (h : ∀ i, 0 < f i → ∃ y, B *ᵥ y ≠ 0 ∧ f i * sq (B *ᵥ y) ≤ ((B *ᵥ y) i)^2)
    {x : ι → ℝ} (hx : x ≠ 0) (hz : B *ᵥ x = 0) :
    (∑ i, f i) ≤ (Fintype.card ι:ℝ)-1 := by
  let s := Module.finrank ℝ B.mulVecLin.range
  have hdim : s+1 ≤ Fintype.card ι := by
    have hp : 0 < Module.finrank ℝ (LinearMap.ker B.mulVecLin) := by
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨x,hz⟩,fun he => hx (congrArg Subtype.val he)⟩
    have hu := B.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hu
    exact (Nat.add_le_add_left hp s).trans hu.le
  obtain ⟨U,hU,he⟩ := orthogonal_image B (s := s) rfl
  have hi (i : κ) : f i ≤ sq (U i) := by
    rcases le_or_gt (f i) 0 with hn|hp
    · exact hn.trans (sq_nonnegative _)
    obtain ⟨y,hy,hl⟩ := h i hp
    obtain ⟨z,hz'⟩ := he y
    rw [hz'] at hy hl
    have hcs : ((U *ᵥ z) i)^2 ≤ sq (U i) * sq z :=
      sum_mul_sq_le_sq_mul_sq univ (U i) z
    have ht : 0 < sq (U *ᵥ z) := (sq_nonnegative _).lt_of_ne
      (Ne.symm fun hu => hy ((sq_zero_iff _).mp hu))
    rw [← hU z] at hcs
    exact le_of_mul_le_mul_right (hl.trans hcs) ht
  apply (sum_le_sum (fun i _ => hi i)).trans
  rw [sum_rows hU,le_sub_iff_add_le]
  exact_mod_cast hdim

end RA18.Weight.Positive
