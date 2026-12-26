module

public import TR03.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The complementary form of both objectives, in the original order of play. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset

variable {ι : Type*} {k m : ℕ} {l : ι → ℝ}

def recip (l : ι → ℝ) : ι → ℝ := fun i => (l i)⁻¹

theorem recip_pos (hl : Positive l) : Positive (recip l) :=
  fun i => inv_pos.mpr (hl i)

@[simp] theorem recip_recip (l : ι → ℝ) : recip (recip l) = l :=
  funext fun i => inv_inv (l i)

theorem elem_nonneg {s : Finset ι} (h : ∀ i ∈ s, 0 ≤ l i) (k : ℕ) :
    0 ≤ elem s k l :=
  sum_nonneg fun _ hI => prod_nonneg fun i hi => h i ((mem_powersetCard.mp hI).1 hi)

theorem elem_pos {s : Finset ι} (hl : Positive l) (hk : k ≤ s.card) :
    0 < elem s k l :=
  Finset.sum_pos (fun _ _ => prod_pos fun i _ => hl i) (powersetCard_nonempty.mpr hk)

variable [Fintype ι]

theorem elem_top_pos (hl : Positive l) (hk : k ≤ Fintype.card ι) :
    0 < elem univ k l := elem_pos hl (by rwa [card_univ])

theorem y_pos (hl : Positive l) (hk : k < Fintype.card ι) : 0 < y k l := by
  exact mul_pos (by positivity) (div_pos (elem_top_pos hl hk) (elem_top_pos hl hk.le))

variable [DecidableEq ι]

theorem elem_compl (hl : Positive l) (hm : k + m = Fintype.card ι) :
    elem univ k l = (∏ i, l i) * elem univ m (recip l) := by
  unfold elem
  rw [mul_sum]
  refine sum_bij' (fun I _ => Iᶜ) (fun J _ => Jᶜ) ?_ ?_
    (fun I _ => compl_compl I) (fun J _ => compl_compl J) ?_
  · intro I hi
    rw [mem_powersetCard,card_compl,(mem_powersetCard.mp hi).2]
    exact ⟨subset_univ _,by omega⟩
  · intro J hj
    rw [mem_powersetCard,card_compl,(mem_powersetCard.mp hj).2]
    exact ⟨subset_univ _,by omega⟩
  · intro I _
    have he := (Finset.prod_pos (s := Iᶜ) fun i _ => hl i).ne'
    simp only [recip,prod_inv_distrib,← prod_mul_prod_compl I l,
      mul_assoc,mul_inv_cancel₀ he,mul_one]

theorem y_compl (hl : Positive l) (hm : k + m = Fintype.card ι) (hp : 0 < m) :
    y k l = (k + 1 : ℝ) * (elem univ (m-1) (recip l) / elem univ m (recip l)) := by
  have he := (Finset.prod_pos (s := univ) fun i _ => hl i).ne'
  rw [y,elem_compl (k := k+1) (m := m-1) hl (by omega),elem_compl hl hm,
    mul_div_mul_left _ _ he]

def invTrace (B : Sq ι) (J : Finset ι) : ℝ := ((principal B J)⁻¹).trace

theorem err_compl (hl : Positive l) (V : Ortho ι) (I : Finset ι) :
    err (gram l V) I = invTrace (gram (recip l) V) Iᶜ := by
  rw [schur (gram_pos hl V),gram_inv hl]
  rfl

theorem pick_compl (hm : k + m = Fintype.card ι) (I : Pick ι k) : I.valᶜ.card = m := by
  rw [card_compl,I.property]
  omega

theorem le_x_compl (hl : Positive l) (hm : k + m = Fintype.card ι) (c : ℝ) :
    c ≤ x k l ↔ ∃ V : Ortho ι, ∀ J : Pick ι m, c ≤ invTrace (gram (recip l) V) J.val := by
  rw [le_x_iff hl (by omega)]
  refine exists_congr fun V => ?_
  constructor
  · intro h J
    have hj := h ⟨J.valᶜ,pick_compl (k := m) (m := k) (by omega) J⟩
    rwa [err_compl hl,compl_compl] at hj
  intro h I
  rw [err_compl hl]
  exact h ⟨_,pick_compl hm I⟩

theorem x_le_compl (hl : Positive l) (hm : k + m = Fintype.card ι) (c : ℝ) :
    x k l ≤ c ↔ ∀ V : Ortho ι, ∃ J : Pick ι m, invTrace (gram (recip l) V) J.val ≤ c := by
  rw [x_le_iff hl (by omega)]
  refine forall_congr' fun V => ?_
  constructor
  · rintro ⟨I,hi⟩
    rw [err_compl hl] at hi
    exact ⟨⟨_,pick_compl hm I⟩,hi⟩
  rintro ⟨J,hj⟩
  refine ⟨⟨J.valᶜ,pick_compl (k := m) (m := k) (by omega) J⟩,?_⟩
  rwa [err_compl hl,compl_compl]

end TR03
