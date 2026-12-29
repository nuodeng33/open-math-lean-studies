module

public import LogRank.JointPickRead

/-! Uniform control of every quadratic test on all later subsets of a prescribed relative size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real StatePick
variable {t L s ε θ : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {z : Matrix X Z ℝ} {S T : Finset X} {g : X → ℝ} {a : ℝ}

def Tracks (z : Matrix X Z ℝ) (T : Finset X) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ S ⊆ T, S.Nonempty → T.card ≤ 2^n*S.card →
    ∀ (D : Matrix Z Z ℝ) (a : ℝ), 0 ≤ a → Moment.opLE D a →
    |Moment.avg S (fun i => z i ⬝ᵥ D *ᵥ z i) - Moment.avg T (fun i => z i ⬝ᵥ D *ᵥ z i)| ≤ ε*a

omit [Fintype X] in
theorem Tilts.tracks (h : Tilts z t T g a) (hz : ∀ i, z i ⬝ᵥ z i ≤ 1)
    (ht : 0 < t) (he : 0 ≤ ε) (hb : 4*(1+(n:ℝ)) ≤ t*ε^2) :
    Tracks z T n ε := by
  intro S hs hn hw D b h₀ hD
  have h₁ := (h.stable ht.le hs hn).trans (add_le_add_right
    (log_scale (hn.mono hs).card_pos hn.card_pos hw) 1)
  have hh : mass ((view z S).rt - (view z T).rt) ≤ (ε/2)^2 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hb,h₁]
  have h₂ (W : Finset X) : mass (view z W).rt ≤ 1 :=
    (view z W).rt_mass.le.trans (avg_bounded hz W)
  have hv := read_diff hD h₀ (by positivity) (h₂ S) (h₂ T) hh
  rwa [dot_trace,dot_trace,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv

theorem slope (hS : 0 < a) (hT : 0 < s) :
    log a - log s ≤ (a-s)/s := by
  have h := Real.log_le_sub_one_of_pos (div_pos hS hT)
  rwa [log_div hS.ne' hT.ne',← div_self hT.ne',← sub_div] at h

omit [Fintype X] in
theorem tangent (h : ∀ S ⊆ T, S.Nonempty →
    merit z t S - L*log (Moment.avg S g+s) ≤ merit z t T - L*log (Moment.avg T g+s))
    (hg : ∀ x, 0 ≤ g x) (hs : 0 < s) (hL : 0 ≤ L) :
    Tilts z t T g (L/(Moment.avg T g+s)) := by
  intro U hu hn
  have hh (W : Finset X) : 0 < Moment.avg W g+s :=
    add_pos_of_nonneg_of_pos (Moment.avg_nonneg (fun i _ => hg i)) hs
  have hv := mul_le_mul_of_nonneg_left (slope (hh U) (hh T)) hL
  rw [mul_div_left_comm,add_sub_add_right_eq_sub] at hv
  linarith only [h U hu hn,hv]

end LogRank.JointPick
