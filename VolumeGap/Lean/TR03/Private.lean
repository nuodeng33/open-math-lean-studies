module

public import TR03.Lower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common positive spectrum with a strict sampling gap and an
arbitrarily large multiplicative loss for every proper menu. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k m j : ℕ}

theorem permute_sets (I J : Finset ι) (hc : I.card = J.card) :
    ∃ e : Equiv.Perm ι, ∀ i ∈ I, e i ∈ J := by
  let a := fun i => i ∈ I
  let b := fun i => i ∈ J
  let _ : DecidablePred a := fun i => inferInstanceAs (Decidable (i ∈ I))
  let _ : DecidablePred b := fun i => inferInstanceAs (Decidable (i ∈ J))
  have he : Fintype.card (Subtype a) = Fintype.card (Subtype b) := by
    change Fintype.card (↥I) = Fintype.card (↥J)
    rw [Fintype.card_coe,Fintype.card_coe,hc]
  let f := Fintype.equivOfCardEq he
  let g : {i // ¬a i} ≃ {i // ¬b i} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,he])
  refine ⟨(Equiv.sumCompl a).symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.sumCompl b)),fun i hi => ?_⟩
  simp only [Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos (show a i from hi),
    Equiv.sumCongr_apply,Sum.map_inl]
  exact (f ⟨i,hi⟩).property

def permute (e : Equiv.Perm ι) : Ortho ι :=
  ⟨Matrix.of (fun i j => if i = e j then (1:ℝ) else 0),by
    rw [mem_orthogonalGroup_iff']
    ext i j
    simp [Matrix.mul_apply,Matrix.one_apply,Function.swap,eq_comm]⟩

theorem gram_permute (l : ι → ℝ) (e : Equiv.Perm ι) :
    gram l (permute e) = diagonal (l ∘ e) := by
  ext i j
  rw [gram,Matrix.mul_apply,diagonal_apply]
  simp [Matrix.mul_diagonal,permute,eq_comm]
  split
  · subst j
    rfl
  · rfl

theorem proper_penalty (S : Finset ι) (hs : k + S.card = Fintype.card ι)
    (hj : 1 ≤ j) (hc : j < (Fintype.card ι).choose k) {t : ℝ} (ht : 0 < t) :
    t⁻¹ ≤ menu k j (recip (bump S t)) := by
  classical
  have hl := recip_pos (bump_pos S ht)
  refine lower_of_private hl (by omega) hj hc _ fun I => ?_
  obtain ⟨e,he⟩ := permute_sets I.val Sᶜ (by rw [I.property,card_compl]; omega)
  refine ⟨permute e,fun J hj' => ?_⟩
  have hn : ¬ I.val ⊆ J.val := fun h =>
    hj' (Subtype.ext (eq_of_subset_of_card_le h (by rw [J.property,I.property])).symm)
  obtain ⟨i,hI,hJ⟩ := not_subset.mp hn
  have hp : Positive (recip (bump S t) ∘ e) := fun u => hl (e u)
  rw [gram_permute,err_diagonal hp]
  have hv := single_le_sum (f := recip (bump S t) ∘ e) (fun u _ => (hp u).le)
    (mem_compl.mpr hJ)
  simpa only [Function.comp_apply,recip,bump,mask,ite_eq_right (mem_compl.mp (he i hI)),
    zero_add] using hv

theorem bump_tail (S : Finset ι) (hs : k + S.card = Fintype.card ι) {t : ℝ} (ht : 0 < t) :
    y k (recip (bump S t)) ≤ (k+1:ℝ) * S.card := by
  have hc : Sᶜ.card = k := by rw [card_compl]; omega
  have h := y_le_tail (recip_pos (bump_pos S ht)) ⟨Sᶜ,hc⟩
  change _ ≤ _ * (∑ i ∈ (Sᶜ)ᶜ, _) at h
  rw [compl_compl] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hp (i : ι) (hi : i ∈ S) : recip (bump S t) i ≤ 1 := by
    simp only [recip,bump,mask,ite_eq_left hi]
    exact inv_le_one_of_one_le₀ (by linarith)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum hp

theorem small_shift (S : Finset ι) (hs : S.card = m+2)
    {c : ℝ} (hc : c < 3*(k+1:ℝ)/(2*(k+2:ℝ))) (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t * B < 1 ∧
      c * (2*(k+2:ℝ)*(m+2:ℝ)) * elem univ (m+2) (bump S t) <
        3*(k+1:ℝ)*elem univ (m+1) (bump S t) := by
  let f (t : ℝ) := 3*(k+1:ℝ)*elem univ (m+1) (bump S t) -
    c * (2*(k+2:ℝ)*(m+2:ℝ)) * elem univ (m+2) (bump S t)
  have hf : Continuous f :=
    (continuous_const.mul (bump_cont S _)).sub (continuous_const.mul (bump_cont S _))
  have he : bump S 0 = mask S := funext fun i => add_zero (mask S i)
  have hp : 0 < f 0 := by
    unfold f
    rw [he,elem_mask,elem_mask,hs,Nat.choose_self,Nat.cast_one,mul_one,
      Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*(k+2:ℝ))).mp hc
    linarith only [mul_lt_mul_of_pos_right hh (by positivity : (0:ℝ) < m+2)]
  let g (t : ℝ) := min (1-t*B) (f t)
  have hg : Continuous g :=
    (continuous_const.sub (continuous_id.mul continuous_const)).min hf
  by_contra! hn
  have hz : g 0 ≤ 0 := by
    refine close_at_zero hg (continuous_const (y := (0:ℝ))) fun t ht => ?_
    by_cases hB : t * B < 1
    · exact min_le_of_right_le (sub_nonpos.mpr (hn t ht hB))
    exact min_le_of_left_le (sub_nonpos.mpr (not_lt.mp hB))
  exact hz.not_gt (lt_min (by norm_num) hp)

/-- A single positive spectrum can force both strict volume-sampling
loss and arbitrarily poor performance of every proper menu. -/
theorem simultaneous_gap (hn : k+(m+2) = Fintype.card ι) {c A : ℝ}
    (hc₁ : 1 < c) (hc : c < 3*(k+1:ℝ)/(2*(k+2:ℝ))) (ha : 0 < A) :
    ∃ l : ι → ℝ, Positive l ∧ c*x k l < y k l ∧
      menu k ((Fintype.card ι).choose k) l = x k l ∧
      ∀ j, 1 ≤ j → j < (Fintype.card ι).choose k → A*y k l < menu k j l := by
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr
    (show m+2 ≤ (univ : Finset ι).card by rw [card_univ]; omega)
  have hs := (mem_powersetCard.mp hS).2
  have hn' : k+S.card = Fintype.card ι := by rw [hs,hn]
  obtain ⟨t,ht,hB,he⟩ := small_shift S hs hc (A*((k+1:ℝ)*S.card))
  have hp := bump_pos S ht
  have hl := recip_pos hp
  refine ⟨_,hl,?_,menu_all hl (by omega),?_⟩
  · have hc' : 0 < c := zero_lt_one.trans hc₁
    have hu := mul_le_mul_of_nonneg_left (spike_cap S hs hn ht) hc'.le
    have hd := elem_top_pos (k := m+2) hp (by omega)
    have hg := (lt_div_iff₀ hd).mpr he
    rw [y_compl hl hn (by omega),recip_recip,show m+2-1 = m+1 by omega]
    rw [mul_div_assoc] at hg
    linarith only [hg,hu]
  intro j hj hj'
  refine lt_of_lt_of_le ?_ (proper_penalty S hn' hj hj' ht)
  rw [← one_div,lt_div_iff₀ ht,mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bump_tail S hn' ht) ha.le) ht.le) hB

end TR03
