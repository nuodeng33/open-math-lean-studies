module

public import RA18.SparsePositiveEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nonnegative overlapping tight charts require total budget at least
one unless some single exchange wins strictly. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Positive
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {C : Matrix κ ι ℝ} {d : ι → ℝ} {e : κ → ℝ} {x : ι → ℝ}

def gain (C : Matrix κ ι ℝ) (e : κ → ℝ) (x : ι → ℝ) (p : ι × κ) :=
  flux C e x p.1 p.2 * (1-(ratio C x p.1 p.2)^2)

theorem total_gain (hp : ∀ y, 0 ≤ energy C d e y) (hz : energy C d e x = 0)
    (hx : ∀ i, 0 < x i) (hb : ∀ j, 0 < (C *ᵥ x) j) :
    ∑ p, gain C e x p = (Fintype.card ι:ℝ) - (∑ i, d i) - ∑ j, e j := by
  unfold gain
  rw [Fintype.sum_prod_type]
  simp only [mul_sub,mul_one,sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => flux C e x i j * (ratio C x i j)^2)]
  simp_rw [row_sum hp hz hx,col_sum e hx hb]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]

private theorem scalar {a b c h : ℝ} (hc : 0 < 1-c^2) (hl : h+b^2 ≤ a^2) :
    (1-c^2)*h ≤ (a-c*b)^2 := by
  calc
    _ ≤ (1-c^2)*(a^2-b^2) := mul_le_mul_of_nonneg_left (by linarith only [hl]) hc.le
    _ ≤ _ := by nlinarith only [sq_nonneg (c*a-b)]

theorem lower (hc : Spread C) (he : ∀ j, 0 < e j)
    (hp : ∀ y, 0 ≤ energy C d e y) (hn : x ≠ 0) (hz : energy C d e x = 0)
    (ho : ∀ i j, ∃ y, y ≠ 0 ∧ energy C d e y + ((C *ᵥ y) j)^2 ≤ (y i)^2) :
    1 ≤ (∑ i, d i) + ∑ j, e j := by
  obtain ⟨_,u,hu,hx,hb⟩ := positive_null hc he hp hn hz
  have hne : u ≠ 0 := by
    obtain ⟨i,_⟩ := Function.ne_iff.mp hn
    exact fun h => (hx i).ne' (congrFun h i)
  have h0 : edges C e u *ᵥ u = 0 := (sq_zero_iff _).mp ((factor hc he hp hu hx hb u).trans hu)
  have htest (p : ι × κ) (h : 0 < gain C e u p) :
      ∃ y, edges C e u *ᵥ y ≠ 0 ∧
        gain C e u p * sq (edges C e u *ᵥ y) ≤ ((edges C e u *ᵥ y) p)^2 := by
    obtain ⟨i,j⟩ := p
    change 0 < flux C e u i j * (1-(ratio C u i j)^2) at h
    have hf := flux_nn hc he hx hb i j
    have hr := pos_of_mul_pos_right h hf
    obtain ⟨y,hy,hl⟩ := ho i j
    have hv := scalar hr hl
    refine ⟨y,?_,?_⟩
    · intro hy'
      have hyy : energy C d e y = 0 := by
        rw [← factor hc he hp hu hx hb,hy']
        exact (sq_zero_iff _).mpr rfl
      have he' := (positive_null hc he hp hy hyy).1 j
      have ho' : (y i - ratio C u i j * (C *ᵥ y) j)^2 = 0 := by
        have ht := edge_sq hc he hx hb y i j
        rw [hy',Pi.zero_apply,zero_pow (by decide : 2 ≠ 0)] at ht
        exact (mul_eq_zero.mp ht.symm).resolve_left (pos_of_mul_pos_left h hr.le).ne'
      have hi := sub_eq_zero.mp (sq_eq_zero_iff.mp ho')
      rw [hi,mul_pow,hyy,zero_add] at hl
      exact (mul_lt_of_lt_one_left (sq_pos_of_ne_zero he') (sub_pos.mp hr)).not_ge hl
    rw [edge_sq hc he hx hb,factor hc he hp hu hx hb]
    change flux C e u i j * (1-(ratio C u i j)^2) * energy C d e y ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv hf
  have hv := leverage _ _ htest hne h0
  rw [total_gain hp hu hx hb] at hv
  linarith

/-- The replacement indices are chosen before the input direction. -/
theorem exchange (hc : Spread C) (he : ∀ j, 0 < e j)
    (hp : ∀ y, 0 ≤ energy C d e y) (hn : x ≠ 0) (hz : energy C d e x = 0)
    (ht : (∑ i, d i) + ∑ j, e j < 1) :
    ∃ i j, ∀ y, y ≠ 0 → (y i)^2 < energy C d e y + ((C *ᵥ y) j)^2 := by
  by_contra! ho
  exact ht.not_ge (lower hc he hp hn hz ho)

end RA18.Weight.Positive
