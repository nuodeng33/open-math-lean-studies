module

public import LogRank.ThinRunIteration
public import LogRank.QuadraticScaleFitBudget
public import LogRank.WeightTollBase

/-! Start the run directly from the real rank bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ThinRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open QuadraticScale (gain powers unscale price)
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

theorem initial (h : Settings p s B k c) (hr : r+1 ≤ B^(29185712*p)) :
    2*√((r:ℝ)+1) ≤ (B:ℝ)^(15050+14592856*p) := by
  have hp := h.toParameters.lo
  have hb : (2:ℝ)^2 ≤ B := by exact_mod_cast (show 4 ≤ B by have := h.toParameters.small;omega)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),← pow_mul]
  have hx : (r:ℝ)+1 ≤ (B:ℝ)^(29185712*p) := by exact_mod_cast hr
  have ht := mul_le_mul hb hx (by positivity) (by positivity)
  rw [← pow_succ'] at ht
  exact ht.trans (pow_le_pow_right₀ (b_one hp) (by omega))

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem start (h : Settings p s B k c) (hf : (commMatrix f).rank ≤ r)
    (hr : r+1 ≤ B^(29185712*p)) (hp : Price (Paths.signed f) (2*√((r:ℝ)+1))) :
    ∃ (d : ℕ) (z : X → Fin d → ℝ),
      StageState f z (fun _ => 1) (fun _ => univ) B c 0 (15050+14592856*p) k k := by
  obtain ⟨d,l,w,hd,hl,hw,ht⟩ := hp.short
  have hb := h.toParameters.lo
  have hk := h.order
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans hr)
  have hc : 29185712*p+1 ≤ Slope.charge B 0 := by
    rw [Slope.charge,pow_zero,mul_one]
    exact le_trans (by have := h.cap;omega) (Nat.le_self_pow (by decide : 3 ≠ 0) B)
  refine ⟨d,l,hk,fun _ => ⟨le_rfl,hk⟩,?_,fun _ => univ_nonempty,?_,?_⟩
  · have hW := width_start (k := Slope.charge B 0 - 1) l hb
      (by rw [Fintype.card_fin,hd];exact hs.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [Nat.sub_add_cancel (by omega)] at hW
    exact hW
  · intro x
    rw [radius,pow_zero,mul_one]
    apply (WeightToll.initial hb hk (fun _ => ⟨le_rfl,hk⟩) (l x)).trans
    exact (mul_le_of_le_one_right (sq_nonneg _) (hl x)).trans
      (pow_le_pow_right₀ (b_one hb) (by decide))
  intro x y _
  apply fits_start
  apply Represents.extend (k := 1) hk
  refine ⟨place (letter (Fin d)) (w y),place_out _ _ (no_letter (Fin d)),?_,?_⟩
  · rw [en_place]
    exact (hw y).trans (pow_le_pow_left₀ (by positivity) (ThinRun.initial h hr) _)
  intro i
  rw [read_letters,sub_dotProduct,ht,ht]

end LogRank.ThinRun
