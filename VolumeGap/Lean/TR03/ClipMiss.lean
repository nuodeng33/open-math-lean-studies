module

public import TR03.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Head misses equal tail inclusions in the elementary-symmetric sum.
The estimates are given in unnormalized form. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Clip
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} {l : ι → ℝ} {k : ℕ}


def miss (k : ℕ) (l : ι → ℝ) (i : ι) : ℝ := elem (univ.erase i) k l

theorem miss_sum (k : ℕ) (l : ι → ℝ) :
    (∑ i, miss k l i) = ((Fintype.card ι - k : ℕ) : ℝ) * elem univ k l := by
  have he (i : ι) : miss k l i =
      ∑ I ∈ powersetCard k univ, if i ∉ I then ∏ j ∈ I, l j else 0 := by
    unfold miss elem
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext I
    simp only [mem_powersetCard,mem_filter,subset_univ,true_and]
    constructor
    · exact fun h => ⟨h.2,fun hi => notMem_erase i univ (h.1 hi)⟩
    exact fun h => ⟨fun j hj => mem_erase.mpr ⟨ne_of_mem_of_not_mem hj h.2,mem_univ _⟩,h.1⟩
  simp_rw [he]
  rw [sum_comm,elem,mul_sum]
  refine sum_congr rfl fun I hI => ?_
  have he' : univ.filter (fun i => i ∉ I) = Iᶜ := by ext; simp
  rw [← sum_filter,he',sum_const,nsmul_eq_mul,card_compl,(mem_powersetCard.mp hI).2]

theorem miss_balance (l : ι → ℝ) (S : Finset ι) (hS : S.card = k) :
    (∑ i ∈ S, miss k l i) =
      ∑ i ∈ Sᶜ, (elem univ k l - miss k l i) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_compl,hS,← miss_sum,
    ← sum_add_sum_compl S,add_sub_cancel_right]

theorem miss_nn (hl : Positive l) (k : ℕ) (i : ι) :
    0 ≤ miss k l i := elem_nonneg (fun j _ => (hl j).le) _

theorem miss_le (hl : Positive l) (k : ℕ) (i : ι) :
    miss k l i ≤ elem univ k l := by
  cases k with
  | zero => simp [miss]
  | succ k =>
    unfold miss
    have he := elem_insert (notMem_erase i univ) k l
    rw [insert_erase (mem_univ i)] at he
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (hl i).le (miss_nn hl k i))

theorem tilt (hl : Positive l) (hk : k ≤ Fintype.card ι) (i : ι) :
    rho univ k l * (elem univ k l - miss k l i) ≤ l i * miss k l i := by
  cases k with
  | zero =>
    simp only [miss,elem_zero,sub_self,mul_zero,mul_one]
    exact (hl i).le
  | succ k =>
    have he (m : ℕ) := elem_insert (notMem_erase i univ) m l
    simp only [insert_erase (mem_univ i)] at he
    rw [rho,div_mul_eq_mul_div,div_le_iff₀ (elem_top_pos hl hk)]
    unfold miss
    rw [he (k+1),he k]
    have h := elem_log l (univ.erase i) (fun j _ => (hl j).le) k (k+1) (by omega)
    linarith only [mul_le_mul_of_nonneg_left h (hl i).le]

theorem missed_count {S H : Finset ι} (hl : Positive l)
    (hS : S.card = k)
    {D : ℝ} (hd : 1 ≤ D) (hsmall : ∀ i ∈ S \ H, l i ≤ D * rho univ k l) :
    ((S \ H).card : ℝ) * rho univ k l ≤ (D+1) * ∑ i ∈ Sᶜ, l i := by
  let E := elem univ k l
  let t := rho univ k l
  have hk : k ≤ Fintype.card ι := hS ▸ card_le_univ S
  have hE : 0 < E := elem_top_pos hl hk
  have ht : 0 ≤ t := div_nonneg (elem_nonneg (fun i _ => (hl i).le) _) hE.le
  have hhead : (∑ _i ∈ S \ H, t * E) ≤ (D+1) * t * ∑ i ∈ S, miss k l i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := H) (s := S))
        (f := miss k l) (fun i _ _ => miss_nn hl _ i)) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' : t * (E - miss k l i) ≤ D * t * miss k l i :=
      (tilt hl hk i).trans (mul_le_mul_of_nonneg_right (hsmall i hi) (miss_nn hl _ i))
    linarith only [hi']
  have htail : t * (∑ i ∈ S, miss k l i) ≤ (∑ i ∈ Sᶜ, l i) * E := by
    rw [miss_balance l S hS,mul_sum,sum_mul]
    exact sum_le_sum fun i _ => (tilt hl hk i).trans
      (mul_le_mul_of_nonneg_left (miss_le hl _ i) (hl i).le)
  rw [sum_const,nsmul_eq_mul] at hhead
  apply le_of_mul_le_mul_right _ hE
  change ((S \ H).card : ℝ) * t * E ≤ _
  linarith only [hhead,mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ D + 1)]

end TR03.Clip
