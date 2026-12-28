module

public import LogRank.JetAdvFit

/-! The half of the labels with small response costs at most one additional nat. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Real
variable {X Y I H L : Type} {n : ℕ}

theorem adv_log_half {T V U : Finset Y} (ht : T.Nonempty) (hv : V.Nonempty)
    (hu : U.Nonempty) (hh : V.card ≤ 2 * U.card) {c : ℝ}
    (hc : log ((T.card:ℝ) / V.card) ≤ c) :
    log ((T.card:ℝ) / U.card) ≤ 1 + c := by
  have ha : (V.card:ℝ) / U.card ≤ 2 := by
    rw [div_le_iff₀ (card_real hu)]
    exact_mod_cast hh
  have hb : log ((V.card:ℝ) / U.card) ≤ 1 :=
    (log_le_sub_one_of_pos (div_pos (card_real hv) (card_real hu))).trans (by linarith only [ha])
  rw [log_div (card_real ht).ne' (card_real hu).ne']
  rw [log_div (card_real ht).ne' (card_real hv).ne'] at hc
  rw [log_div (card_real hv).ne' (card_real hu).ne'] at hb
  linarith only [hb,hc]

theorem adv_op [Fintype H] [Fintype L] {M : Matrix H L ℝ} {t : ℝ}
    (h : opLE (((2:ℝ)^d)⁻¹ • M) t⁻¹) : opLE M ((2:ℝ)^d / t) := by
  intro v
  have ht := h v
  rw [test_scale,inv_pow,inv_mul_le_iff₀ (by positivity)] at ht
  rw [div_eq_mul_inv,mul_pow,mul_assoc]
  exact ht

variable [Fintype I] [Fintype L] [Fintype Z]
  (z : X → Z → ℝ) (x : X) (P : Y → Matrix (Key Z d) I ℝ)
  (C : Matrix L (Key Z d) ℝ)

theorem adv_retain {T V : Finset Y} {c : ℝ} (ht : T.Nonempty) (hs : V ⊆ T)
    (hv : V.Nonempty) (hc : log ((T.card:ℝ) / V.card) ≤ c)
    (hh : V.card ≤ 2 * (small V (fun y => advSample z x (P y)) (stack C I) (n:ℝ)⁻¹).card) :
    ∃ U ⊆ T, U.Nonempty ∧ log ((T.card:ℝ) / U.card) ≤ 1 + c ∧
      ∀ y ∈ U, opLE (F (d := d) z x * spun (C * spread (P y))) ((2:ℝ)^d / n) := by
  classical
  let U := small V (fun y => advSample z x (P y)) (stack C I) (n:ℝ)⁻¹
  change V.card ≤ 2 * U.card at hh
  have hu : U.Nonempty := Finset.card_pos.mp (by have := hv.card_pos; omega)
  have hus : U ⊆ V := by
    intro y hy
    exact (mem_filter.mp hy).1
  refine ⟨U,hus.trans hs,hu,adv_log_half ht hv hu hh hc,?_⟩
  intro y hy
  have he : opLE (advSample z x (P y) * (stack C I)ᵀ) (n:ℝ)⁻¹ := (mem_filter.mp hy).2
  rw [adv_sample_stack] at he
  exact adv_op he

end LogRank.Jet
