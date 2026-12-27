module

public import TR03.ClipHarmonic
public import TR03.Remainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Spectral capping follows from the harmonic objective bound on the head
together with those tail labels which exceed the cap. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Clip
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} {l : ι → ℝ} {k : ℕ}


theorem top_set (l : ι → ℝ) (hk : k ≤ Fintype.card ι) :
    ∃ S : Finset ι, S.card = k ∧ ∀ i ∈ Sᶜ, ∀ j ∈ S, l i ≤ l j := by
  have hn : Nonempty (Pick ι k) := pick_exists hk
  obtain ⟨S,hS⟩ := Finite.exists_max (fun I : Pick ι k => ∑ i ∈ I.val, l i)
  refine ⟨S.val,S.property,?_⟩
  intro i hi j hj
  have he : i ∉ S.val.erase j := fun h => mem_compl.mp hi (mem_erase.mp h).2
  have ht : (insert i (S.val.erase j)).card = k := by
    rw [card_insert_of_notMem he,card_erase_add_one hj,S.property]
  have hu : l i + (∑ z ∈ S.val.erase j, l z) ≤ ∑ z ∈ S.val, l z :=
    (sum_insert he).symm.le.trans (hS ⟨_,ht⟩)
  exact le_of_add_le_add_right (hu.trans_eq (add_sum_erase S.val l hj).symm)

theorem tail_bounds (hl : Positive l) (hk : 0 < k) {S : Finset ι} (hS : S.card = k)
    (ho : ∀ i ∈ Sᶜ, ∀ j ∈ S, l i ≤ l j) :
    rho univ k l ≤ (∑ i ∈ Sᶜ, l i) ∧ (∑ i ∈ Sᶜ, l i) ≤ x k l := by
  have hn : k ≤ Fintype.card ι := hS ▸ card_le_univ S
  refine ⟨(div_le_iff₀ (elem_top_pos hl hn)).mpr (elem_tail hl ⟨S,hS⟩),?_⟩
  exact (le_x_iff hl hn _).mpr ⟨1,fun I =>
    tail_le_err hl (card_pos.mp (hS.symm ▸ hk)) hS.ge ho 1 I⟩

private theorem large_tail (hl : Positive l) (hk : 0 < k)
    {b : ℝ} (hx : x k l < k * b) (S T : Finset ι)
    (hS : S.card = k) (hd : Disjoint S T) :
    (T.card : ℝ) ≤ b * ((∑ i ∈ S, (l i)⁻¹) + ∑ i ∈ T, (l i)⁻¹) := by
  have hb : k ≤ (S ∪ T).card := hS ▸ card_le_card subset_union_left
  have hp : 0 ≤ ∑ i ∈ S ∪ T, (l i)⁻¹ := sum_nonneg fun i _ => (recip_pos hl i).le
  have h := (harmonic hl (S ∪ T) hk hb).trans (mul_le_mul_of_nonneg_right hx.le hp)
  rw [card_union_of_disjoint hd,hS,Nat.add_sub_cancel_left,sum_union hd] at h
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hk : (0:ℝ) < k)
  linarith only [h]

private theorem cap_loss (hl : Positive l) (hk : 0 < k)
    {b : ℝ} (hx : x k l < k * b) {S : Finset ι} (hS : S.card = k)
    {r : ℝ} (hr : 0 ≤ r) (hr' : ∀ i ∈ Sᶜ, l i ≤ r) :
    (∑ i ∈ Sᶜ, l i) - (∑ i ∈ Sᶜ, min b (l i)) ≤
      b * r * (∑ i ∈ S, (l i)⁻¹) := by
  let T := Sᶜ.filter (fun i => b < l i)
  have hd : Disjoint S T :=
    disjoint_left.mpr fun i hi hT => mem_compl.mp (mem_filter.mp hT).1 hi
  have he : (∑ i ∈ Sᶜ, l i) - (∑ i ∈ Sᶜ, min b (l i)) = ∑ i ∈ T, (l i - b) := by
    unfold T
    rw [← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : b < l i
    · rw [ite_eq_left h,min_eq_left h.le]
    rw [ite_eq_right h,min_eq_right (le_of_not_gt h),sub_self]
  rw [he]
  have hh : ∑ i ∈ T, (l i-b) ≤ ∑ i ∈ T, (r - r*b*(l i)⁻¹) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hi
    have h := mul_nonneg (sub_nonneg.mpr (hr' i h₀)) (sub_nonneg.mpr h₁.le)
    apply le_of_mul_le_mul_right _ (hl i)
    rw [sub_mul _ (r*b*(l i)⁻¹),mul_assoc (r*b),inv_mul_cancel₀ (hl i).ne']
    linarith only [h]
  rw [sum_sub_distrib (s := T) (f := fun _ => r),sum_const,nsmul_eq_mul,← mul_sum] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (large_tail hl hk hx S T hS hd) hr]

theorem cap_control (hl : Positive l) (hk : 0 < k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x k l < k * b)
    {S H : Finset ι} (hS : S.card = k) (ht : Sᶜ.Nonempty)
    (ho : ∀ i ∈ Sᶜ, ∀ j ∈ S, l i ≤ l j)
    (hh : H ⊆ S) (hu : ∀ i ∈ H, a ≤ l i) :
    (∑ i ∈ Sᶜ, l i) - (∑ i ∈ Sᶜ, min b (l i)) ≤
      b * ((k:ℝ) * ((∑ i ∈ Sᶜ, l i) / a) + (S \ H).card) := by
  obtain ⟨j,hj,hmax⟩ := Sᶜ.exists_max_image l ht
  have he := cap_loss hl hk hx hS (hl j).le hmax
  refine he.trans ?_
  rw [mul_assoc, mul_sum,← sum_sdiff hh]
  apply mul_le_mul_of_nonneg_left _ hb.le
  have h₁ := sum_le_sum (s := S \ H) (f := fun i => l j * (l i)⁻¹) (g := fun _ => 1)
    (fun i hi => by
      rw [← div_eq_mul_inv]
      exact (div_le_one (hl i)).mpr (ho j hj i (mem_sdiff.mp hi).1))
  have ht' : l j ≤ ∑ i ∈ Sᶜ, l i := single_le_sum (fun i _ => (hl i).le) hj
  have h₂ := sum_le_sum (s := H) (f := fun i => l j * (l i)⁻¹)
    (g := fun _ => (∑ i ∈ Sᶜ, l i) / a) (fun i hi => by
      rw [← div_eq_mul_inv]
      exact div_le_div₀ ((hl j).le.trans ht') ht' ha (hu i hi))
  rw [sum_const,nsmul_eq_mul,mul_one] at h₁
  rw [sum_const,nsmul_eq_mul] at h₂
  have h₃ : (H.card : ℝ) ≤ k := Nat.cast_le.mpr ((card_le_card hh).trans_eq hS)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (div_nonneg ((hl j).le.trans ht') ha.le)]

end TR03.Clip
