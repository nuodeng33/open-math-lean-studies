import FullMinor481
import TwistedTarget481
import Mathlib.Topology.Instances.Matrix

/-! The exterior coordinates of the two lifts of an actual projector. -/
namespace MultiplicationBudget.DropUnion.Twisted481
noncomputable section
abbrev Indices := Fin 8 → Fin 33

def blockDet (P : Mat33) (J K : Indices) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 8 => P (J i) (K j))

theorem blockDet_continuous (J K : Indices) : Continuous (fun P => blockDet P J K) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (continuous_apply (K j)).comp (continuous_apply (J i))

theorem blockDet_frame (F : Fin 8 → E32) (J K : Indices) :
    blockDet (projOfFrame F) J K = wedge F J * wedge F K := by
  let B : Indices → Matrix (Fin 8) (Fin 8) ℝ :=
    fun I => Matrix.of fun i j => F i (I j)
  have h : (Matrix.of fun i j : Fin 8 => projOfFrame F (J i) (K j)) =
      (B J).transpose * B K := by
    ext i j
    rw [Matrix.mul_apply]
    rfl
  unfold blockDet
  rw [h, Matrix.det_mul, Matrix.det_transpose]
  rfl

theorem frame_nonzero (F : Fin 8 → E32) (hF : IsFrame8 F) :
    ∃ J : Indices, wedge F J ≠ 0 :=
  full_minor F hF

theorem frame_reverse (F : Fin 8 → E32) (hF : IsFrame8 F) :
    ∃ F' : Fin 8 → E32, IsFrame8 F' ∧ projOfFrame F' = projOfFrame F ∧
      wedge F' = -wedge F := by
  let σ : Equiv.Perm (Fin 8) := Equiv.swap 0 1
  refine ⟨F ∘ σ, ?_, ?_, ?_⟩
  · intro i j
    change dot33 (F (σ i)) (F (σ j)) = _
    rw [hF]
    simp only [σ.injective.eq_iff]
  · funext i j
    exact Equiv.sum_comp σ (fun k => F k i * F k j)
  · funext J
    let A : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => F i (J j)
    have hs : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by decide)
    change (A.submatrix σ id).det = -A.det
    rw [Matrix.det_permute, hs]
    simp

theorem sheet_minor (z : SheetSpace) (J K : Indices) :
    blockDet z.val.1.val J K = z.val.2 J * z.val.2 K := by
  obtain ⟨F, _, hp, hw⟩ := z.property
  rw [← hp, ← hw, blockDet_frame]

theorem sheet_nonzero (z : SheetSpace) : ∃ J : Indices, z.val.2 J ≠ 0 := by
  obtain ⟨F, hF, _, hw⟩ := z.property
  rw [← hw]
  exact frame_nonzero F hF

theorem sheet_exists (x : Plane) : ∃ z : SheetSpace, z.val.1 = x := by
  obtain ⟨F, hF, he⟩ := OmegaUnion_subset_Gr8 x.property
  exact ⟨⟨(x, wedge F), F, hF, he, rfl⟩, rfl⟩

def otherSheet (z : SheetSpace) : SheetSpace := by
  refine ⟨(z.val.1, -z.val.2), ?_⟩
  obtain ⟨F, hF, hp, hw⟩ := z.property
  obtain ⟨G, hG, he, hg⟩ := frame_reverse F hF
  exact ⟨G, hG, he.trans hp, hg.trans (congrArg Neg.neg hw)⟩

theorem otherSheet_other (z : SheetSpace) : otherSheet (otherSheet z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact neg_neg _

theorem otherSheet_ne (z : SheetSpace) : otherSheet z ≠ z := by
  obtain ⟨J, hJ⟩ := sheet_nonzero z
  intro h
  have h' : -z.val.2 J = z.val.2 J :=
    congrArg (fun w : SheetSpace => w.val.2 J) h
  exact hJ (by linarith)

theorem otherSheet_continuous : Continuous otherSheet := by
  exact (continuous_subtypeVal.fst.prodMk continuous_subtypeVal.snd.neg).subtype_mk _

theorem same_lift {z w : SheetSpace} (hp : w.val.1 = z.val.1)
    (J : Indices) (hj : z.val.2 J ≠ 0) (he : w.val.2 J = z.val.2 J) : w = z := by
  refine Subtype.ext (Prod.ext hp ?_)
  funext K
  apply mul_left_cancel₀ hj
  have hm := sheet_minor w J K
  rw [hp, sheet_minor, he] at hm
  exact hm.symm

theorem sheet_fiber {z w : SheetSpace} (hp : w.val.1 = z.val.1) :
    w = z ∨ w = otherSheet z := by
  obtain ⟨J, hj⟩ := sheet_nonzero z
  have h : w.val.2 J ^ 2 = z.val.2 J ^ 2 := by
    rw [sq, sq, ← sheet_minor, ← sheet_minor, hp]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact Or.inl (same_lift hp J hj h)
  · exact Or.inr (same_lift (z := otherSheet z) hp J (neg_ne_zero.mpr hj) h)

#print axioms blockDet_continuous
#print axioms blockDet_frame
#print axioms frame_nonzero
#print axioms frame_reverse
#print axioms sheet_minor
#print axioms sheet_nonzero
#print axioms sheet_exists
#print axioms otherSheet_other
#print axioms otherSheet_ne
#print axioms otherSheet_continuous
#print axioms same_lift
#print axioms sheet_fiber
end
end MultiplicationBudget.DropUnion.Twisted481
