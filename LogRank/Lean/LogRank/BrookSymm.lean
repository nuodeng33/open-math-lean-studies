module

public import LogRank.BrookSymmLink

/-! The commutative associative positive product on all truncated word labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

def product (Z : Type) [Fintype Z] (d : ℕ) : Bi Z d :=
  center Z d * Arc.link Z d

theorem product_cost : Cost (product Z d) 16 :=
  ((cost_one center_short).comp link_cost zero_le_one).weaken (by norm_num)

theorem center_product : center Z d * product Z d = product Z d := by
  rw [product,← Matrix.mul_assoc,center_sq]

theorem product_link (hv : central v) (h₀ : v (empty Z d) = 0) (x : Duo Z d → ℝ) :
    v ⬝ᵥ (product Z d *ᵥ x) = v ⬝ᵥ (Arc.link Z d *ᵥ x) := by
  rw [product,← mulVec_mulVec,center_left hv h₀]

theorem product_comm (x y : Coef Z d) :
    product Z d *ᵥ Moment.tens x y = product Z d *ᵥ Moment.tens y x := by
  rw [product,← mulVec_mulVec,← mulVec_mulVec]
  exact center_test (fun _ hv => link_swap hv x y)

theorem product_left (x y : Coef Z d) :
    product Z d *ᵥ Moment.tens (center Z d *ᵥ x) y =
    product Z d *ᵥ Moment.tens x y := by
  rw [product,← mulVec_mulVec,← mulVec_mulVec]
  exact center_test (fun _ hv => link_center_left hv x y)

theorem product_right (x y : Coef Z d) :
    product Z d *ᵥ Moment.tens x (center Z d *ᵥ y) =
    product Z d *ᵥ Moment.tens x y := by
  rw [product_comm,product_left,product_comm]

theorem product_assoc (x y z : Coef Z d) :
    product Z d *ᵥ Moment.tens (product Z d *ᵥ Moment.tens x y) z =
    product Z d *ᵥ Moment.tens x (product Z d *ᵥ Moment.tens y z) := by
  simp only [product,← mulVec_mulVec]
  apply center_test
  intro v hv
  rw [link_center_left hv,link_center_right hv,link_assoc]

theorem entry_tens {I J K : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : Matrix K (I × J) ℝ) (i : I) (j : J) (k : K) :
    (M *ᵥ Moment.tens (Pi.single i 1) (Pi.single j 1)) k = M k (i,j) := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,Moment.tens,Pi.single_apply,mul_ite]

theorem ext_tens {I J K : Type} [Fintype I] [Fintype J]
    {A B : Matrix K (I × J) ℝ}
    (he : ∀ (x : I → ℝ) (y : J → ℝ),
      A *ᵥ Moment.tens x y = B *ᵥ Moment.tens x y) : A = B := by
  ext k ⟨i,j⟩
  rw [← entry_tens A i j k,← entry_tens B i j k,he]

theorem product_symm (i a b : Key Z d) :
    product Z d i (a,b) = product Z d i (b,a) := by
  rw [← entry_tens (product Z d) a b i,← entry_tens (product Z d) b a i,product_comm]

theorem product_support :
    product Z d * kronecker (center Z d) (center Z d) = product Z d := by
  apply ext_tens
  intro x y
  rw [← mulVec_mulVec,kron_tens,product_left,product_right]

end LogRank.Square.Fast.Brook
