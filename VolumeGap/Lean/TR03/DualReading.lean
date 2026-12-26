module

public import TR03.DualLoss
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

variable {r k m : ℕ}

/-- Repeated samples are legal internally. A decision on them reads at
most k actual input coordinates, which can be extended to exactly k. -/
theorem readings (f : Fin m → ν) (w : Fin m → ℝ) (J : Pick (Fin m) k)
    (hk : k ≤ Fintype.card ν) (r : ℕ) :
    ∃ I : Pick ν k, ∃ E : Matrix I.val J.val ℝ,
    (selectRows f w r)ᵀ * inc J.val = inc I.val * E := by
  have hh : (J.val.image f).card ≤ k := card_image_le.trans_eq J.property
  obtain ⟨I,hI,hc⟩ := exists_superset_card_eq hh hk
  let S := (selectRows f w r)ᵀ * inc J.val
  have hz : (inc Iᶜ)ᵀ * S = 0 := by
    ext i j
    have hne : f j.val ≠ i.val := fun he =>
      mem_compl.mp i.property (hI (mem_image.mpr ⟨j.val,j.property,he⟩))
    have he (a : ν) : S a j = if f j.val = a then Real.sqrt (w j.val / (8*r)) else 0 := by
      simp [S,inc,selectRows,Matrix.mul_apply,mul_ite]
    rw [Matrix.mul_apply]
    simp [he,inc,ite_mul,hne]
  refine ⟨⟨I,hc⟩,(inc I)ᵀ * S,?_⟩
  change S = inc I * ((inc I)ᵀ*S)
  rw [← Matrix.mul_assoc,eq_sub_of_add_eq (split_identity I),Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc,hz,Matrix.mul_zero,sub_zero]

def rootDiag (l : ι → ℝ) := diagonal (fun i => Real.sqrt (l i))

omit [Fintype ι] in
theorem root_sym (l : ι → ℝ) : (rootDiag l)ᵀ = rootDiag l := diagonal_transpose _

theorem root_gram {l : ι → ℝ} (hl : Positive l) : rootDiag l * rootDiag l = diagonal l := by
  rw [rootDiag,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hl i).le)

theorem cut {l : ι → ℝ} (hl : Positive l) (hk : k ≤ Fintype.card ι) :
    ∃ J : Pick ι k, ∃ Q : Sq ι,
      inc J.val * (inc J.val)ᵀ * rootDiag l + Q = rootDiag l ∧
      (inc J.val)ᵀ*Q=0 ∧ en Q ≤ x k l := by
  obtain ⟨J,hj⟩ := (x_le_iff hl hk _).mp le_rfl 1
  rw [gram_one,err_diagonal hl] at hj
  let I := J.valᶜ
  refine ⟨J,inc I * ((inc I)ᵀ * rootDiag l),?_,?_,?_⟩
  · rw [← Matrix.mul_assoc (inc I),← Matrix.add_mul,split_identity,Matrix.one_mul]
  · rw [← Matrix.mul_assoc,inc_orth,Matrix.zero_mul]
  rw [en_iso (inc_isometry I),en_rows,transpose_mul,transpose_transpose,root_sym,
    ← Matrix.mul_assoc,Matrix.mul_assoc (inc I)ᵀ (rootDiag l),root_gram hl,sandwich,principal,
    submatrix_diagonal _ _ Subtype.val_injective,trace_diagonal]
  exact (sum_finset_coe l I).le.trans hj


theorem compress {l : Fin (2*r) → ℝ} (hl : Positive l) (hr : 0 < r)
    (hn : r ≤ Fintype.card ν) (U : Matrix ν (Fin (2*r)) ℝ) (hu : Uᵀ*U=1) :
    ∃ I : Pick ν r, ∃ T : Matrix I.val ν ℝ,
      en ((1 - inc I.val * T)ᵀ * (U*rootDiag l)) ≤ 193 * x r l := by
  have hk : r ≤ Fintype.card (Fin (2*r)) := by rw [Fintype.card_fin]; omega
  obtain ⟨J,Q,hq,hq',he⟩ := cut hl hk
  have hj : Fintype.card J.val = r := by rw [Fintype.card_coe,J.property]
  have : Nonempty J.val := Fintype.card_pos_iff.mp (by rwa [hj])
  have : Nonempty (Fin (2*r)) := Fintype.card_pos_iff.mp (hr.trans_le hk)
  have hx : (U * inc J.val)ᵀ * (U * inc J.val) = 1 := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hu,Matrix.one_mul,inc_isometry]
  obtain ⟨f,w,hs,ht⟩ := chooseRows hx hu hj (Fintype.card_fin _)
  let S := selectRows f w r
  have hd : (rootDiag l)ᵀ * rootDiag l = diagonal l := by rw [root_sym,root_gram hl]
  obtain ⟨L,F,hf⟩ := fit_small hl hk (rootDiag l) hd (S*U) ht.posSemidef
  obtain ⟨W,hw⟩ := fit_large U hu J.val _ Q hq hq' he S hs ht.posSemidef (inc L.val * F) hf
  obtain ⟨I,E,hE⟩ := readings f w L hn r
  change Sᵀ * inc L.val = inc I.val * E at hE
  refine ⟨I,E * F * W,?_⟩
  have hc : inc I.val * (E*F*W) = Sᵀ * (inc L.val * F) * W := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hE,Matrix.mul_assoc Sᵀ]
  rw [hc,transpose_sub,transpose_one,Matrix.sub_mul,Matrix.one_mul]
  simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc] at hw ⊢
  exact hw

end TR03.Dual
