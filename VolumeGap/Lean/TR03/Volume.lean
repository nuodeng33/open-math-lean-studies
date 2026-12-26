module

public import TR03.Minors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The volume average is an upper bound, and equality forces simultaneous
equalization at a single orientation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k m : ℕ} {l : ι → ℝ}

theorem precision_average (hl : Positive l) (hm : k + (m+1) = Fintype.card ι) (V : Ortho ι) :
    ∑ J ∈ powersetCard (m+1) univ,
        (principal (gram (recip l) V) J).det * invTrace (gram (recip l) V) J =
      ∑ J ∈ powersetCard (m+1) univ,
        (principal (gram (recip l) V) J).det * y k l := by
  have hc : m+1 ≤ Fintype.card ι := by omega
  have hE := (elem_top_pos (recip_pos hl) hc).ne'
  rw [trace_sum (recip_pos hl) V hc,← sum_mul,sum_minors _ V hc,
    show Fintype.card ι - m = k+1 by omega,y_compl hl hm (by omega),Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel]
  field_simp

theorem x_le_y (hl : Positive l) (hk : k < Fintype.card ι) : x k l ≤ y k l := by
  obtain ⟨m,hm⟩ : ∃ m, k + (m+1) = Fintype.card ι := ⟨Fintype.card ι - k - 1,by omega⟩
  refine (x_le_compl hl hm _).mpr fun V => ?_
  have hn : (powersetCard (m+1) (univ : Finset ι)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  obtain ⟨J,hJ,h⟩ := exists_le_of_sum_le hn (precision_average hl hm V).le
  exact ⟨⟨J,(mem_powersetCard.mp hJ).2⟩,
    le_of_mul_le_mul_left h (pos_principal (gram_pos (recip_pos hl) V) J).det_pos⟩

theorem equal_on_all (hl : Positive l) (hm : k + (m+1) = Fintype.card ι) (V : Ortho ι)
    (hV : ∀ J : Pick ι (m+1), y k l ≤ invTrace (gram (recip l) V) J.val)
    (J : Pick ι (m+1)) :
    invTrace (gram (recip l) V) J.val = y k l := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (hV J)
  have hp (I : Finset ι) := (pos_principal (gram_pos (recip_pos hl) V) I).det_pos
  have ha := (precision_average hl hm V).not_gt
  apply ha
  refine sum_lt_sum (fun I hi => mul_le_mul_of_nonneg_left
    (hV ⟨I,(mem_powersetCard.mp hi).2⟩) (hp I).le) ?_
  exact ⟨J.val, mem_powersetCard.mpr ⟨subset_univ _,J.property⟩,mul_lt_mul_of_pos_left h (hp _)⟩

/-- Hitting the volume upper bound requires one orientation which
equalizes the error on every coordinate selection. -/
theorem equality_iff (hl : Positive l) (hk : k < Fintype.card ι) :
    x k l = y k l ↔ ∃ V : Ortho ι, ∀ I : Pick ι k, err (gram l V) I.val = y k l := by
  constructor
  · intro hx
    obtain ⟨m,hm⟩ : ∃ m, k + (m+1) = Fintype.card ι := ⟨Fintype.card ι-k-1,by omega⟩
    obtain ⟨V,hV⟩ := (le_x_compl hl hm (y k l)).mp hx.ge
    refine ⟨V,fun I => ?_⟩
    rw [err_compl hl]
    exact equal_on_all hl hm V hV ⟨I.valᶜ,pick_compl hm I⟩
  rintro ⟨V,hV⟩
  exact le_antisymm (x_le_y hl hk) ((le_x_iff hl hk.le _).mpr ⟨V,fun I => (hV I).ge⟩)

theorem strict_iff (hl : Positive l) (hk : k < Fintype.card ι) :
    x k l < y k l ↔ ∀ V : Ortho ι, ∃ I : Pick ι k, err (gram l V) I.val ≠ y k l := by
  rw [lt_iff_le_and_ne,and_iff_right (x_le_y hl hk),ne_eq,equality_iff hl hk]
  simp only [not_exists,not_forall]

end TR03
