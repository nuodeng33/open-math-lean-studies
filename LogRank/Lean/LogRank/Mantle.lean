module

public import LogRank.MantleMatrix

/-! One additive Gaussian endpoint works for every prior and every
right contraction. The grid is fixed before the prior is chosen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mantle

open Finset Matrix Angle

variable {I X Z Y : Type} [Fintype I] [Fintype X] [Fintype Z]
  {H : ℕ} {n b e : ℝ} {z : X → Z → ℝ} {F : Matrix X I ℝ}
  {V : Y → I → ℝ} {P : X → Finset Y}

theorem uniform {l : ℕ} {s : ℕ → ℝ} {A : ℕ → X → Matrix X I ℝ}
    (hH : 16 ≤ H) (hn : n = (2 : ℝ)^H) (hl : l = 2^20 * H)
    (hb : 1 ≤ b) (hs : ∀ j ≤ l, s j = scale b l j)
    (hs0 : ∀ j, 0 ≤ s j) (ha : ∀ j, Fit z (s j) F (A j))
    (ht : ∀ j x, (bill z (s j) (A j) x).trace ≤ n^4)
    (p : X → ℝ) (hp : Paths.Mass p) (L : Matrix X X ℝ)
    (hlk : Bridge p (2*b*l) z L) (D : Matrix I I ℝ) (hd : short D)
    (Q : X → Matrix I I ℝ) (hq : ∀ x, short (Q x)) :
    let G := blend l (fun j => bill z (s j) (A j))
    32 * |tiltBill p L Q (fun x => Dᵀ * G x * D)| ≤
      price p (fun x => Dᵀ * G x * D) + 1/n^8 := by
  let B (j : ℕ) (x : X) := Dᵀ * bill z (s j) (A j) x * D
  let f j := price p (B j)
  let g j := tiltBill p L Q (B j)
  have hl0 : 0 < l := by rw [hl]; omega
  have hf (j : ℕ) : 0 ≤ f j ∧ f j ≤ n^4 :=
    fee_range hp hd ((ha j).bill_psd (hs0 j)) (ht j)
  have hz (j : ℕ) (hj : j < l) : (g j)^2 ≤ 9 * (f j * (f (j+1)-f j)) := by
    have hm : s (j+1) < s j ∧ delta (s j) (s (j+1)) = 2*b*l := by
      rw [hs j hj.le,hs (j+1) hj]
      exact scale_step hb hl0 j
    have he := hlk.2
    rw [← hm.2] at he
    have h := transport (hs0 (j+1)) hm.1 (fit_mul (ha (j+1)) D)
      (fit_mul (ha j) D) hp.1 hlk.1 he Q hq
    rw [bill_mul,bill_mul] at h
    exact h
  dsimp only
  rw [blend_mul,blend_tilt,blend_price]
  apply (weighted (f := f) (fun j _ => (hf j).1) hz).trans
  apply add_le_add le_rfl
  have hw := tail hH hn
  rw [← hl] at hw
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf l).2
    (pow_nonneg ratio_pos.le l)) (by norm_num : (0:ℝ) ≤ 8192)).trans hw

theorem endpoint (hH : 16 ≤ H) (hn : n = (2 : ℝ)^H) (hb : 1 ≤ b) (he : 0 ≤ e)
    (h : ∀ t : ℝ, b ≤ t → ∃ A, Fit z t F A ∧ (∀ x, (bill z t A x).trace ≤ n^4) ∧
       ∀ x y, y ∈ P x → V y ⬝ᵥ bill z t A x *ᵥ V y ≤ e) :
    ∃ (G : X → Matrix I I ℝ) (t : ℝ), (∀ x, (G x).PosSemidef) ∧
      (∀ x, (G x).trace ≤ n^6) ∧ (∀ x y, y ∈ P x → V y ⬝ᵥ G x *ᵥ V y ≤ n*e) ∧
      (∀ x v, (F x ⬝ᵥ v)^2 ≤ v ⬝ᵥ G x *ᵥ v) ∧ 0 ≤ t ∧ t ≤ 2^22 * (H : ℝ) * b ∧
      ∀ p : X → ℝ, Paths.Mass p → ∀ L, Bridge p t z L → ∀ D : Matrix I I ℝ, short D →
      ∀ Q : X → Matrix I I ℝ, (∀ x, short (Q x)) →
        32 * |tiltBill p L Q (fun x => Dᵀ * G x * D)| ≤
          price p (fun x => Dᵀ * G x * D) + 1/n^8 := by
  let l : ℕ := 2^20 * H
  let s j := max b (scale b l j)
  have hl : 0 < l := by unfold l; omega
  have hs (j : ℕ) (hj : j ≤ l) : s j = scale b l j :=
    max_eq_right (scale_floor hb hl hj)
  have hb' : 0 < b := by linarith
  have hs0 (j : ℕ) : 0 ≤ s j := hb'.le.trans (le_max_left _ _)
  choose A hA htr hV using fun j => h (s j) (le_max_left _ _)
  let B (j : ℕ) := bill z (s j) (A j)
  have hw := (weight_cap l).trans (size_floor hH hn)
  have hn1 : 1 ≤ n := le_trans (by norm_num) (size_floor hH hn)
  refine ⟨blend l B,2*b*l,?_,?_,?_,?_,by positivity,?_,
    uniform hH hn rfl hb hs hs0 hA htr⟩
  · intro x
    exact posSemidef_sum _ fun j _ =>
      ((hA j).bill_psd (hs0 j) x).smul (pow_nonneg ratio_pos.le j)
  · intro x
    rw [blend,Matrix.trace_sum]
    calc
      _ ≤ ∑ j ∈ range l, ratio^j * n^4 := sum_le_sum fun j _ => by
        rw [trace_smul,smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (htr j x) (pow_nonneg ratio_pos.le _)
      _ ≤ n * n^4 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hw (by positivity)
      _ = n^5 := by ring
      _ ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  · intro x y hy
    rw [blend_value]
    calc
      _ ≤ ∑ j ∈ range l, ratio^j * e := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hV j x y hy) (pow_nonneg ratio_pos.le j)
      _ ≤ n * e := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw he
  · intro x v
    rw [blend_value]
    have hv (j : ℕ) : (F x ⬝ᵥ v)^2 ≤ v ⬝ᵥ B j x *ᵥ v := (hA j).cost_floor (hs0 j) x v
    apply le_trans _ (single_le_sum (f := fun j => ratio^j * (v ⬝ᵥ B j x *ᵥ v))
      (fun j _ => mul_nonneg (pow_nonneg ratio_pos.le _) ((sq_nonneg _).trans (hv j)))
      (mem_range.mpr hl))
    simpa only [pow_zero,one_mul] using hv 0
  · unfold l
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) H) hb'.le]

end LogRank.Mantle
