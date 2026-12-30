module

public import LogRank.TorchLift

/-! At any temperature at least one, the rank coordinates give uniform
bounds for the trace and for columns vanishing at the anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Torch

open Finset Matrix LogRankConjecture Angle Compression Real

open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {n r m : ℕ} {a t c : ℝ} {z : X → Z → ℝ} {x : X} {f : X → Y → Bool} {w : Bool}
    {F : Matrix X I ℝ} {V : Y → I → ℝ} {A : X → Matrix X I ℝ}

theorem exists_fit (hn : 2 ≤ n) (ha : 1 ≤ a) (z : X → Z → ℝ) (F : Matrix X I ℝ) :
    ∃ A, Fit (extend z F n) a F A :=
  fit (zero_lt_one.trans_le ha) (reader Z I n) (read hn z F)

private theorem price (hn : 2 ≤ n) (ha : 1 ≤ a) (h : Fit (extend z F n) a F A)
    (x : X) (v : I → ℝ) :
    v ⬝ᵥ bill (extend z F n) a A x *ᵥ v ≤ ((F *ᵥ v) x)^2 + (n:ℝ)^2 * en v := by
  have h₀ := h.cost_cap (zero_lt_one.trans_le ha) x v _ (read hn z F)
  apply h₀.trans
  apply add_le_add le_rfl
  exact (div_le_self (nn _) ha).trans_eq (read_energy Z v n)

theorem trace_bound (hn : 2 ≤ n) (ha : 1 ≤ a) (h : Fit (extend z F n) a F A)
    (hi : Fintype.card I ≤ n) (hf : ∀ i, en (F i) ≤ n) (x : X) :
    (bill (extend z F n) a A x).trace ≤ (n:ℝ)^4 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ n := by linarith only [hn']
  have hc (j : I) : (bill (extend z F n) a A x) j j ≤ (n:ℝ)^3 := by
    have hh := price hn ha h x (Pi.single j 1)
    rw [mulVec_single_one,single_dotProduct,mulVec_single_one,col_apply,col_apply,
      en,single_dotProduct,Pi.single_eq_same,one_mul,mul_one] at hh
    have hx : F x j ^ 2 ≤ n :=
      (single_le_sum (f := fun i => F x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)).trans
        ((en_sum _).symm.trans_le (hf x))
    linarith only [hh,hx,le_self_pow₀ h₁ (by decide : 2 ≠ 0),
      mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))]
  rw [Matrix.trace]
  apply (sum_le_sum (s := univ) (fun j _ => hc j)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,pow_succ' (n:ℝ) 3]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

theorem anchor_bound (hn : 2 ≤ n) (ha : 1 ≤ a) (h : Fit (extend z F n) a F A)
    {v : I → ℝ} (hv : en v ≤ n) (hx : (F *ᵥ v) x = 0) :
    v ⬝ᵥ bill (extend z F n) a A x *ᵥ v ≤ (n:ℝ)^4 := by
  have hh := price hn ha h x v
  rw [hx,zero_pow (by decide : 2 ≠ 0),zero_add] at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left hv (by positivity))).trans
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by decide)

end LogRank.Torch
