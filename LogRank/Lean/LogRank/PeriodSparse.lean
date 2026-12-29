module

public import LogRank.PeriodEffect

/-! The mean response of a fixed tensor test is small after thinning. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable {h c m : ℕ} {S : Finset Y} {u : Y → Fin h → ℝ}

omit [Fintype Y] in
theorem lift_mean (hs : S.Nonempty) (hu : ∀ y ∈ S, en (u y) = 1)
    (ht : Thin m S u) {U : Angle.Functions (Fin h)} (hd : 8*finrank ℝ U ≤ h)
    (F : Angle.Frame U) :
    avg S (fun y => en (lift F.op m *ᵥ mono (u y) m)) ≤ 2 / 2^m := by
  let f := fun y => if 1/2 < en (F.op *ᵥ u y) then (1:ℝ) else 0
  have hb : avg S f ≤ 1 / 2^m := by
    rw [avg,div_le_div_iff₀ (card_real hs) (by positivity)]
    have hf : ∑ y ∈ S, f y = ((hits S u F).card:ℝ) := by
      rw [hits]
      simp [f]
    rw [hf,mul_comm,one_mul]
    exact_mod_cast (ht U hd F).le
  have hh (y) (hy : y ∈ S) :
      en (lift F.op m *ᵥ mono (u y) m) ≤ 1 / 2^m + f y := by
    rw [lift_evaluate]
    unfold f
    split
    · have he : en (F.op *ᵥ u y) ≤ 1 :=
        (Jet.proj_contractive F.trans F.idem _).trans_eq (hu _ hy)
      exact (pow_le_one₀ (en_nn _) he).trans (le_add_of_nonneg_left (by positivity))
    next hn =>
      rw [add_zero,← one_pow m (M := ℝ),← div_pow]
      exact pow_le_pow_left₀ (en_nn _) (le_of_not_gt hn) _
  apply (avg_mono hh).trans
  rw [avg_add,avg_const hs]
  linarith only [hb,show 2 / (2:ℝ)^m = 1 / 2^m + 1 / 2^m by ring]

omit [Fintype Y] in
theorem union_effect (hs : S.Nonempty) (hu : ∀ y ∈ S, en (u y) = 1)
    (ht : Thin m S u) (U : I → Angle.Functions (Fin h))
    (hd : ∀ i, 8*finrank ℝ (U i) ≤ h) (hc : 64*Fintype.card I ≤ 2^m) :
    ∃ E : Matrix (Fin m → Fin h) (Fin m → Fin h) ℝ, Contractive E ∧ Eᵀ = E ∧
      (∀ w, 0 ≤ response E w) ∧
      avg S (fun y => response E (mono (u y) m)) ≤ 1/32 ∧
      (∀ y ∈ S, ∀ i, u y ∈ U i → 1/2 ≤ response E (mono (u y) m)) := by
  let F (i) := Classical.choice (Angle.frameOfSpace (U i))
  obtain ⟨E,he,ht',hn,hl,hh⟩ :=
    effect (fun i => lift (F i).op m) (fun i => lift_short _ _)
  refine ⟨E,he,ht',hn,?_,?_⟩
  · apply (avg_mono (U := S) (fun y _ => hl (mono (u y) m))).trans
    rw [avg_sum]
    apply (sum_le_card_nsmul _ _ (2 / (2:ℝ)^m)
      (fun i _ => lift_mean hs hu ht (hd i) (F i))).trans
    rw [card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hp : 64*(Fintype.card I:ℝ) ≤ 2^m := by exact_mod_cast hc
    linarith only [hp]
  intro y hy i hi
  have hk := hh (mono (u y) m) i (by rw [lift_action,(F i).fix hi])
  rw [en_mono,hu _ hy,one_pow] at hk
  linarith only [hk]

end LogRank.Periods
