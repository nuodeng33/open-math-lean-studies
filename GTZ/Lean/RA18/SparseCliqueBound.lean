module

public import RA18.SparseCliqueSigns
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Under the normalization in which every removal has a unit row,
the two-deletion test bounds every outside row as well. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Clique
open Matrix Finset
variable {ι : Type} {r : ℕ} {A : Matrix ι (Fin r) ℝ} {T : Finset ι}

private theorem express (ha : Covers A T) {c : ι → ℝ} (hc : ∀ i ∈ T, c i ≠ 0)
    (b : Fin r → ℝ) : ∃ z : ι → ℝ, ∑ i ∈ T, (c i*z i) • A i = b := by
  classical
  have hi : Function.Injective (cut A T).mulVec := by
    intro x y he
    by_contra hn
    have hz : cut A T *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
    have hv (i) (hh : i ∈ T) : A i ⬝ᵥ (x-y) = 0 := congrFun hz ⟨i,hh⟩
    have hx := ha _ (sub_ne_zero.mpr hn)
    rw [sum_eq_zero (fun i hh => by rw [hv i hh,zero_pow (by decide : 2 ≠ 0)])] at hx
    exact (sq_nonnegative _).not_gt hx
  obtain ⟨u,hu⟩ := (Matrix.mulVec_injective_iff.mp hi).vecMul_surjective b
  refine ⟨fun i => if h : i ∈ T then u ⟨i,h⟩ / c i else 0,?_⟩
  change u ᵥ* cut A T = b at hu
  rw [vecMul_eq_sum] at hu
  apply Eq.trans _ hu
  rw [← T.sum_attach]
  exact sum_congr rfl fun i _ => by
    simp only [dite_eq_left i.property,mul_div_cancel₀ _ (hc _ i.property)]
    rfl

variable [Fintype ι] {w : ι → ℝ}

theorem all_rows (hc : T.card = r+1) (ha : Covers A T)
    (hu : ∀ i ∈ T, sq (A i) = 1) (hg : ∀ x, gap A w T x = sq x)
    (ho : Obstructed A w) (k : ι) : sq (A k) ≤ 1 := by
  classical
  by_cases hk : k ∈ T
  · exact (hu _ hk).le
  obtain ⟨c,hd,he,hn⟩ := dependence hc ha hu
  obtain ⟨z,hz⟩ := express ha he (A k)
  refine signed_energy A c hd hn (A k) z hz ?_
  intro i hi j hj hij
  have hji' : j ∈ T.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  let S := (T.erase i).erase j
  have hks : k ∉ S := fun hm => hk (mem_of_mem_erase (mem_of_mem_erase hm))
  have hs : (insert k S).card = r := by
    rw [card_insert_of_notMem hks]
    unfold S
    rw [card_erase_of_mem hji',card_erase_of_mem hi,hc]
    have hlt := card_erase_lt_of_mem hji'
    rw [card_erase_of_mem hi,hc] at hlt
    omega
  obtain ⟨x,hx,hg'⟩ := ho _ hs
  apply pair_bound (hu i hi) (hu j hj) hx
  have hw := hg x
  rw [gap,← sum_erase_add _ _ hi,← sum_erase_add _ _ hji'] at hw
  rw [gap,sum_insert hks] at hg'
  change sq x + ((A *ᵥ x) k)^2 ≤ ((A *ᵥ x) i)^2 + ((A *ᵥ x) j)^2
  unfold S at hg'
  linarith only [hw,hg']

theorem normalized (hc : T.card = r+1) (ha : Covers A T)
    (hu : ∀ i ∈ T, sq (A i) = 1) (hg : ∀ x, gap A w T x = sq x)
    (ho : Obstructed A w) (hp : ∀ i, 0 < w i) : 1 ≤ ∑ i, w i := by
  have hb := all_rows hc ha hu hg ho
  have ht (j : Fin r) : (∑ i ∈ T, (A i j)^2) - ∑ i, w i * (A i j)^2 = 1 := by
    have he := hg (Pi.single j 1)
    simp only [gap,cost,mulVec,sq_dot,dotProduct_single_one,Pi.single_eq_same] at he
    exact he
  have he := sum_congr (s₁ := univ) rfl (fun j _ => ht j)
  rw [sum_sub_distrib,sum_comm,sum_comm (s := univ) (t := univ),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  simp_rw [← mul_sum] at he
  change (∑ i ∈ T, sq (A i)) - ∑ i, w i * sq (A i) = (r:ℝ) at he
  rw [sum_congr rfl hu,sum_const,hc,nsmul_eq_mul,mul_one,Nat.cast_succ] at he
  have hl : ∑ i, w i * sq (A i) ≤ ∑ i, w i :=
    sum_le_sum fun i _ => mul_le_of_le_one_right (hp i).le (hb i)
  linarith only [hl,he]

end RA18.Weight.Clique
