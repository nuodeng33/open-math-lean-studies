module

public import RA18.SparseCliquePair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A dependence of r+1 normalized rows has full support. After
multiplying by its coefficients, all pairwise inner products are negative. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Clique
open Matrix Finset
variable {ι : Type} {r : ℕ} {A : Matrix ι (Fin r) ℝ} {T : Finset ι}

def Covers (A : Matrix ι (Fin r) ℝ) (T : Finset ι) : Prop :=
  ∀ x : Fin r → ℝ, x ≠ 0 → sq x < ∑ i ∈ T, (A i ⬝ᵥ x)^2

private theorem strict_product {u v x : Fin r → ℝ}
    (hu : sq u = 1) (hv : sq v = 1)
    (h : sq x < (u ⬝ᵥ x)^2 + (v ⬝ᵥ x)^2) :
    0 < (u ⬝ᵥ x)*(v ⬝ᵥ x)*(u ⬝ᵥ v) := by
  have he := sq_nonnegative (x - (u ⬝ᵥ x) • u - (v ⬝ᵥ x) • v)
  rw [sq_dot] at he hu hv h
  simp only [sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    hu,hv,dotProduct_comm x u,dotProduct_comm x v,dotProduct_comm v u] at he
  linarith only [he,h]

private theorem pair_data (hc : T.card = r+1) (ha : Covers A T)
    (hu : ∀ i ∈ T, sq (A i) = 1) {c : ι → ℝ} (hd : ∑ i ∈ T, c i • A i = 0)
    {i j : ι} (hi : i ∈ T) (hj : j ∈ T) (hn : i ≠ j) :
    ∃ s t : ℝ, c i*s + c j*t = 0 ∧ 0 < s*t*(A i ⬝ᵥ A j) := by
  classical
  have hji : j ∈ T.erase i := mem_erase.mpr ⟨hn.symm,hj⟩
  have ht : ((T.erase i).erase j).card < r := by
    have h₁ := card_erase_lt_of_mem hji
    have h₂ := card_erase_lt_of_mem hi
    omega
  obtain ⟨x,hx,he⟩ := small_cut A ht
  have hz (k) (hk : k ∈ (T.erase i).erase j) : A k ⬝ᵥ x = 0 := he k hk
  refine ⟨A i ⬝ᵥ x,A j ⬝ᵥ x,?_,strict_product (hu _ hi) (hu _ hj) ?_⟩
  · have hq := congrArg (fun u => u ⬝ᵥ x) hd
    simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct] at hq
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hji,
      sum_eq_zero (fun k hk => by rw [hz k hk,mul_zero]),zero_add,add_comm] at hq
    exact hq
  have hq := ha x hx
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hji,
    sum_eq_zero (fun k hk => by rw [hz k hk,zero_pow (by decide : 2 ≠ 0)]),
    zero_add,add_comm] at hq
  exact hq

theorem dependence (hc : T.card = r+1) (ha : Covers A T)
    (hu : ∀ i ∈ T, sq (A i) = 1) :
    ∃ c : ι → ℝ, (∑ i ∈ T, c i • A i) = 0 ∧ (∀ i ∈ T, c i ≠ 0) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c i * c j * (A i ⬝ᵥ A j) < 0 := by
  have hl : ¬ LinearIndepOn ℝ A T := by
    intro h
    have he := LinearIndependent.fintype_card_le_finrank h
    change Fintype.card ↥T ≤ Module.finrank ℝ (Fin r → ℝ) at he
    rw [Fintype.card_coe,hc,Module.finrank_pi,Fintype.card_fin] at he
    omega
  obtain ⟨c,hd,k,hk,hp⟩ := not_linearIndepOn_finset_iff.mp hl
  have hn (i) (hi : i ∈ T) : c i ≠ 0 := by
    by_cases h : i = k
    · exact h.symm ▸ hp
    obtain ⟨s,t,hs,ht⟩ := pair_data hc ha hu hd hi hk h
    intro hz
    rw [hz,zero_mul,zero_add] at hs
    have hv := (mul_eq_zero.mp hs).resolve_left hp
    rw [hv,mul_zero,zero_mul] at ht
    exact ht.false
  refine ⟨c,hd,hn,fun i hi j hj hij => ?_⟩
  obtain ⟨s,t,hs,ht⟩ := pair_data hc ha hu hd hi hj hij
  have hg : A i ⬝ᵥ A j ≠ 0 := right_ne_zero_of_mul ht.ne'
  have hx : s ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht.ne')
  apply lt_of_mul_lt_mul_right _ ht.le
  rw [zero_mul]
  have hm : c j*t = -(c i*s) := eq_neg_of_add_eq_zero_right hs
  calc
    _ = (c i*s)*(c j*t)*(A i ⬝ᵥ A j)^2 := by ring
    _ < 0 := by
      rw [hm,mul_neg,← pow_two]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero (hn i hi) hx)))
        (sq_pos_of_ne_zero hg)

end RA18.Weight.Clique
