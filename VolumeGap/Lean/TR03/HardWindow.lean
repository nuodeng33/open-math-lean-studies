module

public import TR03.HardBlock
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choosing a block of inexpensive diagonal entries. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Window (j k p : ℕ) : Prop where
  size : 0 < k
  cover : k ≤ p ^ 2
  tall : 3 * k ≤ 4 * j
  short : j ≤ k
  pad : k ≤ j + p
  half : 2 * p ≤ k

def scale (k p : ℕ) : ℝ := (p : ℝ) ^ 2 / k
def cut (k p : ℕ) : ℝ := (k : ℝ) / (4096 * p)

variable {j k p : ℕ}

theorem Window.pos (h : Window j k p) : 0 < (p : ℝ) := by
  suffices p ≠ 0 by positivity
  rintro rfl
  have h₁ := h.cover
  rw [zero_pow (by decide)] at h₁
  exact (not_le.mpr h.size) h₁

theorem Window.scale_pos (h : Window j k p) : 0 < scale k p := by
  have := h.pos
  have := h.size
  unfold scale
  positivity

theorem Window.scale_le (h : Window j k p) : scale k p ≤ p := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast h.size
  have he : (p : ℝ) ≤ k := by exact_mod_cast (show p ≤ k by have := h.half; omega)
  rw [scale,div_le_iff₀ hk,pow_two]
  exact mul_le_mul_of_nonneg_left he h.pos.le

theorem Window.scale_cut (h : Window j k p) : scale k p * cut k p = p / 4096 := by
  have hp := h.pos
  have hk : 0 < (k : ℝ) := by exact_mod_cast h.size
  unfold scale cut
  field_simp

theorem cheap {H : Sq ι} (hH : H.PosDef) (w : Window (Fintype.card ι) k p)
    (hs : H.trace < cut k p) :
    ∃ I : Finset ι, Iᶜ.card = p ∧ ∀ i ∈ Iᶜ, H i i ≤ 1 / (512 * p) := by
  classical
  let A := univ.filter fun i => H i i ≤ 1 / (512 * p)
  have hp := w.pos
  have hbad : Aᶜ.card * (1 / (512 * p : ℝ)) < cut k p := by
    refine lt_of_le_of_lt ?_ hs
    rw [Matrix.trace]
    calc
      _ = ∑ _i ∈ Aᶜ, (1:ℝ) / (512 * p) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ Aᶜ, H i i := sum_le_sum fun i hi => le_of_not_ge fun h =>
        (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hH.diag_pos.le
  unfold cut at hbad
  field_simp at hbad
  have hfew : 8 * Aᶜ.card < k := by
    have : 8 * (Aᶜ.card : ℝ) < k := by linarith only [hbad]
    exact_mod_cast this
  rw [card_compl] at hfew
  obtain ⟨J,hj,hc⟩ := exists_subset_card_eq (show p ≤ A.card by
    have := w.half
    have := w.tall
    omega)
  refine ⟨Jᶜ,?_,?_⟩
  · rwa [compl_compl]
  rw [compl_compl]
  exact fun i hi => (mem_filter.mp (hj hi)).2


def surge {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (δ : ℝ) (p : ℕ) (W : Matrix α κ ℝ) (U : Matrix β κ ℝ) : Prop :=
  (slack U δ).trace ≤ 3*p ∧ 256*(p:ℝ)^2 ≤ (W * slack U δ * Wᵀ).trace

theorem surge_witness (Y : Matrix ι κ ℝ) (w : Window (Fintype.card ι) (Fintype.card κ) p)
    (hs : (ridge Y (scale (Fintype.card κ) p)).trace < cut (Fintype.card κ) p) :
    ∃ I : Finset ι, Iᶜ.card = p ∧ surge (scale (Fintype.card κ) p) p (rows Y Iᶜ) (rows Y I) := by
  let δ := scale (Fintype.card κ) p
  have hδ : 0 < δ := w.scale_pos
  have hd := ridge_pos Y hδ
  obtain ⟨I,hI,hU⟩ := cheap hd w hs
  have hp := w.pos
  refine ⟨I,hI,?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_left ((ridge_sub Y I hδ).trans hs.le) hδ.le
    change scale (Fintype.card κ) p * _ ≤ scale (Fintype.card κ) p * _ at hu
    rw [w.scale_cut] at hu
    have ht : (Fintype.card κ : ℝ) ≤ I.card + 2*(p:ℝ) := by
      have := w.pad
      rw [card_compl] at hI
      have := card_le_univ I
      exact_mod_cast (show Fintype.card κ ≤ I.card + 2*p by omega)
    rw [slack_trace _ hδ,Fintype.card_coe]
    linarith only [ht,hu,hp]
  · have hd' := pos_principal hd Iᶜ
    have hdiag (i : ↥Iᶜ) : 512 * (p:ℝ) ≤ (principal (ridge Y δ) Iᶜ)⁻¹ i i := by
      have ht := reciprocal_diag hd' (show (0:ℝ) < 1 / (512*p:ℝ) by positivity) i
        (hU i.val i.property)
      simpa only [one_div,inv_inv] using ht
    have hu := sum_le_sum (s := univ) (fun i _ => hdiag i)
    change (∑ _i : ↥Iᶜ, 512 * (p:ℝ)) ≤ ((principal (ridge Y δ) Iᶜ)⁻¹).trace at hu
    rw [sum_const,card_univ,Fintype.card_coe,hI,nsmul_eq_mul,inverse_block Y I hδ,trace_add,trace_smul,smul_eq_mul,trace_one,
      Fintype.card_coe,hI] at hu
    have hv : δ * p ≤ (p:ℝ) * p := mul_le_mul_of_nonneg_right w.scale_le hp.le
    change 256 * (p:ℝ)^2 ≤ (rows Y Iᶜ * slack (rows Y I) δ * (rows Y Iᶜ)ᵀ).trace
    linarith only [hu,hv,sq_nonneg (p:ℝ)]

end TR03.Hard
