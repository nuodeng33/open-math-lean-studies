module

public import LogRank.SquareSlotJet
public import LogRank.SquareSlot

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {A : Matrix I J ℝ} {B : Matrix J K ℝ} {a b : ℝ}

/-- Squared operator bound. -/
def Cost (A : Matrix I J ℝ) (a : ℝ) : Prop :=
  ∀ x, en (A *ᵥ x) ≤ a * en x

theorem cost_one (h : Moment.Contractive A) : Cost A 1 := fun x => by
  rw [one_mul]
  exact h x

theorem Cost.weaken (h : Cost A a) (hab : a ≤ b) : Cost A b :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hab (en_nn x))

theorem Cost.comp (h : Cost A a) (g : Cost B b) (ha : 0 ≤ a) : Cost (A * B) (a*b) := by
  intro x
  rw [← mulVec_mulVec, mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (g _) ha)

theorem en_factor (a : ℝ) (x : I → ℝ) : en (a • x) = a^2 * en x := by
  rw [en,en,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem en_pair (x : I → ℝ) (y : J → ℝ) : en (Moment.tens x y) = en x * en y :=
  Moment.tens_sq _ _

theorem en_vec_equiv (e : I ≃ J) (v : J → ℝ) :
    en (fun i => v (e i)) = en v := by
  rw [en_sum,en_sum]
  exact e.sum_comp (fun i => v i ^ 2)

theorem en_prod (x : I × J → ℝ) :
    en x = ∑ i, en (fun j => x (i,j)) := by
  rw [en_sum,Fintype.sum_prod_type]
  simp only [en_sum]

theorem en_prod' (x : I × J → ℝ) :
    en x = ∑ j, en (fun i => x (i,j)) := by
  rw [en_sum,Fintype.sum_prod_type_right]
  simp only [en_sum]

theorem en_diff (x y : I → ℝ) :
    en (x-y) ≤ 2*(en x+en y) := by
  simpa [sub_eq_add_neg, en] using en_add x (-y)

theorem en_dual (x : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z, (z ⬝ᵥ x)^2 ≤ c * en z) : en x ≤ c := by
  rcases (en_nn x).eq_or_lt with hx|hx
  · exact hx.symm.trans_le hc
  apply le_of_mul_le_mul_right _ hx
  rw [← sq]
  exact h x

theorem Cost.transp (h : Cost A a) (ha : 0 ≤ a) : Cost Aᵀ a := by
  intro v
  apply en_dual _ (mul_nonneg ha (en_nn v))
  intro z
  rw [adjoint, transpose_transpose]
  have hc : ((A *ᵥ z) ⬝ᵥ v)^2 ≤ en (A *ᵥ z) * en v := Angle.cs _ _
  exact hc.trans ((mul_le_mul_of_nonneg_right (h z) (en_nn v)).trans_eq (mul_right_comm _ _ _))

omit [Fintype I] [Fintype K] in
theorem kron_apply (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (x : J × L → ℝ) (i : I) (k : K) :
    (kronecker A B *ᵥ x) (i,k) =
    (A *ᵥ fun j => (B *ᵥ fun l => x (j,l)) k) i := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  exact mul_assoc _ _ _

omit [Fintype I] [Fintype K] in
theorem kron_apply' (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (x : J × L → ℝ) (i : I) (k : K) :
    (kronecker A B *ᵥ x) (i,k) =
    (B *ᵥ fun l => (A *ᵥ fun j => x (j,l)) i) k := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type_right,mul_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  change A i j * B k l * _ = _
  ring

theorem Cost.kron_head (h : Cost A a) (B : Matrix K L ℝ) (x : J × L → ℝ) :
    en (kronecker A B *ᵥ x) ≤ a * ∑ j, en (B *ᵥ fun l => x (j,l)) := by
  rw [en_prod']
  simp only [kron_apply]
  refine (sum_le_sum fun k _ => h (fun j => (B *ᵥ fun l => x (j,l)) k)).trans_eq ?_
  rw [← mul_sum]
  simp only [en_sum]
  rw [sum_comm]

theorem Cost.kron_tail {B : Matrix K L ℝ} (h : Cost B b)
    (A : Matrix I J ℝ) (x : J × L → ℝ) :
    en (kronecker A B *ᵥ x) ≤ b * ∑ l, en (A *ᵥ fun j => x (j,l)) := by
  rw [en_prod]
  simp only [kron_apply']
  refine (sum_le_sum fun i _ => h (fun l => (A *ᵥ fun j => x (j,l)) i)).trans_eq ?_
  rw [← mul_sum]
  simp only [en_sum]
  rw [sum_comm]

theorem Cost.kron {B : Matrix K L ℝ} (h : Cost A a) (g : Cost B b) (ha : 0 ≤ a) :
    Cost (kronecker A B) (a*b) := by
  intro x
  apply (h.kron_head B x).trans
  rw [en_prod x,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sum]
  exact sum_le_sum fun j _ => g _

end LogRank.Square
