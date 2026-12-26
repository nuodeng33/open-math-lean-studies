module

public import RA18.WeightModel
public import RA18.SparseSupport
public import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring

/-! Exact moment reduction. The unordered coordinate pairs include
the diagonal, so their number is r(r+1)/2. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} {r : ℕ}

/-- The independent entries of the row outer product. -/
def moment (A : Matrix ι (Fin r) ℝ) (i : ι) : Sym2 (Fin r) → ℝ :=
  Sym2.lift ⟨fun j k => A i j * A i k,fun _ _ => mul_comm _ _⟩

def cut (A : Matrix ι (Fin r) ℝ) (S : Finset ι) : Matrix S (Fin r) ℝ :=
  A.submatrix Subtype.val id

theorem moment_value (A : Matrix ι (Fin r) ℝ) (S : Finset ι) (w : ι → ℝ)
    (x : Fin r → ℝ) :
    (∑ i ∈ S, w i * ((A *ᵥ x) i)^2) =
      ∑ j, ∑ k, (∑ i ∈ S, w i • moment A i) (Sym2.mk j k) * (x j * x k) := by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,moment,Sym2.lift_mk,sum_mul]
  conv_rhs =>
    enter [2,k]
    rw [sum_comm]
  rw [sum_comm (s := univ) (t := S)]
  refine sum_congr rfl fun i _ => ?_
  simp only [mulVec,dotProduct,pow_two,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

theorem moment_transfer [Fintype ι] {A : Matrix ι (Fin r) ℝ} {S : Finset ι} {v w : ι → ℝ}
    (he : (∑ i ∈ S, v i • moment A i) = ∑ i, w i • moment A i) (x : Fin r → ℝ) :
    (∑ i : S, v i.val * ((cut A S *ᵥ x) i)^2) = ∑ i, w i * ((A *ᵥ x) i)^2 := by
  change (∑ i ∈ S.attach, v i.val * ((A *ᵥ x) i.val)^2) = _
  rw [sum_attach S (fun i => v i * ((A *ᵥ x) i)^2),moment_value,moment_value,he]

theorem cut_injective [Fintype ι] {A : Matrix ι (Fin r) ℝ} {S : Finset ι} {v w : ι → ℝ}
    (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (he : (∑ i ∈ S, v i • moment A i) = ∑ i, w i • moment A i) :
    Function.Injective (cut A S).mulVec := by
  intro x y h
  have hz : cut A S *ᵥ (x-y) = 0 := by rw [mulVec_sub,h,sub_self]
  have hf := moment_transfer he (x-y)
  rw [hz] at hf
  simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),mul_zero,sum_const_zero] at hf
  apply sub_eq_zero.mp
  apply ha
  rw [mulVec_zero]
  ext i
  have hi := single_le_sum (f := fun j => w j * ((A *ᵥ (x-y)) j)^2)
    (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (mem_univ i)
  have hi' := le_of_mul_le_mul_left ((hi.trans hf.ge).trans_eq (mul_zero (w i)).symm) (hw i)
  exact sq_eq_zero_iff.mp (le_antisymm hi' (sq_nonneg _))

theorem support_card [Fintype ι] {A : Matrix ι (Fin r) ℝ}
    (ha : Function.Injective A.mulVec) (hl : LinearIndependent ℝ (moment A)) :
    r ≤ Fintype.card ι ∧ Fintype.card ι ≤ r * (r+1) / 2 := by
  constructor
  · have hi := LinearMap.finrank_le_finrank_of_injective (f := A.mulVecLin) ha
    simpa only [Module.finrank_pi,Fintype.card_fin] using hi
  have hz := hl.fintype_card_le_finrank
  rwa [Module.finrank_pi,Sym2.card,Fintype.card_fin,Nat.choose_two_right,
    Nat.add_sub_cancel,mul_comm] at hz

end RA18.Weight
