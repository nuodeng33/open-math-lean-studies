module

public import LogRank.EquinoxPurity

/-! Two tails around the root mean square for every contraction, with unrestricted mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment
variable [Fintype H] [Fintype J] {x : X → H → ℝ} {y : Y → H → ℝ}

theorem positive_root {a b : ℝ} (h : 0 < a) : a ≤ √b ↔ a^2 ≤ b := by
  rcases le_or_gt 0 b with hb|hb
  · exact Real.le_sqrt h.le hb
  rw [Real.sqrt_eq_zero_of_nonpos hb.le]
  exact iff_of_false h.not_ge (not_le.mpr (hb.trans_le (sq_nonneg _)))

theorem cost_bound (hU : U.Nonempty) (hV : V.Nonempty) {b : ℝ} (hL : 0 < L)
    (hb : b^2 ≤ (4 + 2*log ((U.card:ℝ)/V.card))/L) :
    (V.card:ℝ) ≤ U.card * exp (2 - L*b^2/2) := by
  have h₀ := card_real hU
  have h₁ := card_real hV
  have hh := (le_div_iff₀ hL).mp hb
  rw [Real.log_div h₀.ne' h₁.ne'] at hh
  rw [← Real.log_le_log_iff h₁ (mul_pos h₀ (exp_pos _)),
    Real.log_mul h₀.ne' (exp_pos _).ne',log_exp]
  linarith only [hh]

theorem Aligned.measure (h : Aligned f U T x y) (hp : Peak f L U T)
    {D : Matrix J H ℝ} (hD : Contractive D) {b : ℝ} (hb : 0 < b) :
    let a := √(Moment.avg U (fun i => test D (x i)))
    ((U.filter fun i => a + b < √(test D (x i))).card:ℝ) ≤
      U.card * exp (2-L*b^2/2) ∧
    ((U.filter fun i => √(test D (x i)) < a - b).card:ℝ) ≤
      U.card * exp (2-L*b^2/2) := by
  intro a
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have cost (V : Finset X) (hv : V.Nonempty) (hi : V ⊆ U)
      (he : b ≤ |√(Moment.avg V (fun i => test D (x i))) - a|) :
      (V.card:ℝ) ≤ U.card * exp (2 - L*b^2/2) :=
    cost_bound h.row hv hp.pos
      ((positive_root hb).mp (he.trans (h.left_cover hp hv hi hD)))
  constructor
  · let V := U.filter fun i => a + b < √(test D (x i))
    by_cases hv : V.Nonempty
    · refine cost V hv (filter_subset _ _) ?_
      have he : (a+b)^2 ≤ Moment.avg V (fun i => test D (x i)) := by
        rw [← avg_const hv ((a+b)^2)]
        refine avg_mono fun i hi => ?_
        exact (positive_root (by positivity : 0 < a+b)).mp
          (mem_filter.mp hi).2.le
      have ht := (positive_root (by positivity : 0 < a+b)).mpr he
      exact (show b ≤ √(Moment.avg V (fun i => test D (x i)))-a
        by linarith only [ht]).trans (le_abs_self _)
    · change (V.card:ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hv, card_empty,Nat.cast_zero]
      positivity
  · let V := U.filter fun i => √(test D (x i)) < a - b
    by_cases hv : V.Nonempty
    · refine cost V hv (filter_subset _ _) ?_
      obtain ⟨i,hi⟩ := hv
      have hz := (sqrt_nonneg _).trans (mem_filter.mp hi).2.le
      have he : Moment.avg V (fun i => test D (x i)) ≤ (a-b)^2 :=
        avg_le ⟨i,hi⟩ (fun j hj => (Real.sqrt_le_iff.mp (mem_filter.mp hj).2.le).2)
      have ht := Real.sqrt_le_iff.mpr ⟨hz,he⟩
      rw [abs_sub_comm]
      exact (show b ≤ a-√(Moment.avg V (fun i => test D (x i)))
        by linarith only [ht]).trans (le_abs_self _)
    · change (V.card:ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero]
      positivity

end LogRank.Equinox
