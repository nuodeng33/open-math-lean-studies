module

public import LogRank.LookupContrast

/-! Substitution of rows of a largest minor. In the resulting
coordinates every smaller minor has absolute determinant at
most one, even with an arbitrary subset of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

def Bounded (a : X → Vec r) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : I → X) (e : I ↪ Fin r),
    |(Matrix.of (fun i j => a (u i) (e j))).det| ≤ 1

theorem small_minors [Fintype I] [DecidableEq I]
    (h₀ : ∃ s : Fin r → X, ∀ i j, a (s i) j = if i=j then 1 else 0)
    (h₁ : ∀ l : Fin r → X, |(Matrix.of fun i => a (l i)).det| ≤ 1)
    (u : I → X) (e : I ↪ Fin r) :
    |(Matrix.of (fun i j => a (u i) (e j))).det| ≤ 1 := by
  classical
  obtain ⟨s,hs⟩ := h₀
  let K := {j // j ∉ Set.range e}
  let E : I ⊕ K ≃ Fin r :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl K)).trans
      (Equiv.sumCompl (fun j => j ∈ Set.range e))
  let v : I ⊕ K → X := Sum.elim u (fun i => s i.val)
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i => a (v (E.symm i))
  have hM : |M.det| ≤ 1 := h₁ _
  let A : Matrix I I ℝ := Matrix.of fun i j => a (u i) (e j)
  let B : Matrix I K ℝ := Matrix.of fun i j => a (u i) j.val
  have hh : M.submatrix E E = fromBlocks A B 0 1 := by
    ext i j
    simp only [submatrix_apply,M,of_apply,Equiv.symm_apply_apply]
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      cases j with
      | inl j =>
        have hn : i.val ≠ e j := fun h => i.property ⟨j,h.symm⟩
        change a (s i.val) (e j) = 0
        rw [hs,ite_eq_right hn]
      | inr j =>
        change a (s i.val) j.val = (1 : Matrix K K ℝ) i j
        rw [hs,Matrix.one_apply]
        simp [Subtype.val_inj]
  rw [← det_submatrix_equiv_self E M,hh,det_fromBlocks_zero₂₁,det_one,mul_one] at hM
  exact hM

theorem minor_of_basis
    (s : Fin r → X) (c : Fin r → Y) (v : Y → Vec r)
    (he : ∀ x y, dot (a x) (v y) = F x y)
    (hv : ∀ y j, v y j = F (s j) y)
    (hp : 0 < |(F.submatrix s c).det|)
    (hm : ∀ l, |(F.submatrix l c).det| ≤ |(F.submatrix s c).det|) : Bounded a := by
  let A : Matrix (Fin r) (Fin r) ℝ := F.submatrix s c
  have heq (l : Fin r → X) : (Matrix.of fun i => a (l i))*A = F.submatrix l c := by
    ext i j
    have hh := he (l i) (c j)
    simp only [dot,hv] at hh
    exact hh
  have hI : (Matrix.of fun i => a (s i)) = 1 := by
    have hh := congrArg (· * A.adjugate) (heq s)
    change _ = A * A.adjugate at hh
    rw [Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,Matrix.mul_one] at hh
    exact (smul_right_injective (Matrix (Fin r) (Fin r) ℝ) (abs_pos.mp hp)) hh
  intro I _ _ u e
  refine small_minors ⟨s,fun i j => ?_⟩ (fun l => ?_) u e
  · exact (congrFun (congrFun hI i) j).trans Matrix.one_apply
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul,← abs_mul,← det_mul,heq]
  exact hm l

end LogRank.Charts
