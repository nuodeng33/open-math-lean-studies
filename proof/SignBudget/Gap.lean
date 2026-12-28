module

public import SignBudget.Amplifier
public import SignBudget.Composition

@[expose] public section

/-!
# End-to-end dyadic gap amplification

Each Chebyshev block halves the remaining number of bits, up to six
extra bits. Subtracting twelve makes the next size exactly a ceiling
division by two. The remaining ceiling terms have a quadratic sum.
-/

set_option autoImplicit false

open Set Polynomial
noncomputable section
namespace SignBudget

namespace Amplifier

theorem overhead_step (b : ℕ) :
    12*(b+1) + (b+1)^2/4 = 12*b+b^2/4 + 12 + (b+1)/2 := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, b = 2*r ∨ b = 2*r+1 := ⟨b/2,by omega⟩
  rcases hr with h|h <;> rw [h] <;> ring_nf <;> omega

theorem dyadic_le {a b : ℕ} (h : a ≤ b) :
    ((2:ℝ)^b)⁻¹ ≤ ((2:ℝ)^a)⁻¹ :=
  (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) h)

theorem x_moves {δ : ℝ} : Moves X δ δ := by
  intro x hx
  simpa using And.intro hx hx

theorem x_free : Feasible 0 X := ⟨_, Built.start, Built.start.x_mem⟩

theorem scaled_gap (L b : ℕ) {δ r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hδ : r*((2:ℝ)^L)⁻¹ ≤ δ)
    (hL : L ≤ 12+2^b) :
    ∃ p, Feasible (L-12 + 12*b + b^2/4) p ∧ Moves p δ (r*((2:ℝ)^13)⁻¹) := by
  induction b generalizing L δ with
  | zero =>
    have h : L ≤ 13 := by simpa using hL
    exact ⟨_, x_free.mono (Nat.zero_le _), x_moves.restrict
      ((mul_le_mul_of_nonneg_left (dyadic_le h) hr.le).trans hδ)⟩
  | succ b ih =>
    by_cases h : L ≤ 12+2^b
    · obtain ⟨p,hp,hm⟩ := ih L hδ h
      exact ⟨_, hp.mono (by have := overhead_step b; omega), hm⟩
    have hpos : 0 < 2^b := by positivity
    have hbits : b < 2^b := Nat.lt_two_pow_self
    rw [pow_succ] at hL
    let t := (L+1)/2
    let a := (b+5)/2
    have hle : a ≤ t := by unfold a t; omega
    have hbig : 2*t ≤ 4^a := by
      calc
        _ ≤ 2^b*2^4 := by unfold t; omega
        _ = 2^(b+4) := (pow_add _ _ _).symm
        _ ≤ 2^(2*a) := pow_le_pow_right₀ (by norm_num) (by unfold a; omega)
        _ = 4^a := by rw [pow_mul]; norm_num
    obtain ⟨p,hp,hm⟩ := scaled_block t a hle hbig hr hr'
    have hx := (mul_le_mul_of_nonneg_left
      (dyadic_le (show L ≤ 2*t by unfold t; omega)) hr.le).trans hδ
    obtain ⟨q,hq,hrq⟩ := ih (t+6) le_rfl (by unfold t; omega)
    refine ⟨_, (hp.comp hq).mono ?_, (hm.restrict hx).comp hrq⟩
    have := overhead_step b
    unfold t a
    omega

end Amplifier

open Amplifier in
/-- Take any `b` for which `L-12 ≤ 2^b`. Only `L` contributes at leading
order if `b` is chosen by a ceiling logarithm. -/
theorem gap_to_constant (L b : ℕ) {δ : ℝ} (hδ : ((2:ℝ)^L)⁻¹ ≤ δ)
    (hL : L ≤ 12+2^b) :
    ∃ p, Feasible (L-12 + 12*b + b^2/4) p ∧ Moves p δ ((2:ℝ)^13)⁻¹ := by
  simpa using scaled_gap L b (δ:=δ) (r := 1) (by norm_num) le_rfl (by simpa using hδ) hL

namespace Amplifier

/-- A cubic for the last fixed number of steps. -/
def cubic : Poly := C (1/2) * (X * (C 3 - X * X))

def c (x : ℝ) := x * (3 - x*x) / 2

theorem cubic_feasible : Feasible 2 cubic := by
  have hs := Built.start.gate Built.start.x_mem Built.start.x_mem
  have h := hs.gate hs.x_mem (Submodule.sub_mem _ (hs.const_mem 3) (made _ _ _))
  exact ⟨_,h,scale (1/2) (made _ _ _)⟩

theorem cubic_eval (x : ℝ) : cubic.eval x = c x ∧ -cubic.eval (-x) = c x := by
  simp only [cubic,c,eval_mul,eval_sub,eval_C,eval_X]
  constructor <;> ring

theorem c_error (x : ℝ) : 1-c x = (1-x)^2 * (2+x)/2 := by unfold c; ring

theorem c_range {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ c x ∧ c x ≤ 1 := by
  constructor
  · unfold c
    nlinarith [mul_nonneg hx (show 0 ≤ 1-x*x by nlinarith)]
  · linarith [c_error x,show 0 ≤ (1-x)^2 * (2+x) by positivity]

theorem cubic_moves {δ σ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∈ Icc δ (1:ℝ), σ ≤ c x) : Moves cubic δ σ := by
  intro x hx
  have hr := c_range (hδ.trans hx.1) hx.2
  rw [(cubic_eval x).1, (cubic_eval x).2]
  exact ⟨⟨h x hx,hr.2⟩,⟨h x hx,hr.2⟩⟩

def grow (j : ℕ) : ℝ := min (1/2) (((11:ℝ)/8)^j * (2^13)⁻¹)

theorem cubic_growth (j : ℕ) : Moves cubic (grow j) (grow (j+1)) := by
  refine cubic_moves (by unfold grow; positivity) ?_
  intro x hx
  have h₀ : 0 ≤ x := le_trans (by unfold grow; positivity) hx.1
  rcases le_total (1/2) x with h | h
  · exact le_trans (min_le_left _ _) (h.trans (c_range h₀ hx.2).1)
  have h₁ : 11/8*x ≤ c x := by
    unfold c
    nlinarith [mul_nonneg h₀ (show 0 ≤ 1/4 - x*x by nlinarith)]
  have hj : (11/8)^j * (2^13)⁻¹ ≤ x ∨ 1/2 ≤ x := by
    exact (min_le_iff.mp hx.1).symm
  rcases hj with h₂ | h₂
  · refine le_trans (min_le_right _ _) (le_trans ?_ h₁)
    rw [pow_succ]
    linarith
  · exact le_trans (min_le_left _ _) (h₂.trans (c_range h₀ hx.2).1)

theorem raise_half (j : ℕ) :
    ∃ p, Feasible (2*j) p ∧ Moves p ((2:ℝ)^13)⁻¹ (grow j) := by
  induction j with
  | zero =>
    rw [show grow 0 = ((2:ℝ)^13)⁻¹ by norm_num [grow]]
    exact ⟨X, x_free, x_moves⟩
  | succ j ih =>
    obtain ⟨p,hp,hm⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨_,hp.comp cubic_feasible,hm.comp (cubic_growth j)⟩

def finish (j : ℕ) : ℝ := 1 - 2/3 * ((2:ℝ)^(2^j : ℕ))⁻¹

theorem finish_step (j : ℕ) : Moves cubic (finish j) (finish (j+1)) := by
  have hb : ((2:ℝ)^(2^j : ℕ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h₀ : 0 ≤ finish j := by unfold finish; linarith
  refine cubic_moves h₀ ?_
  intro x hx
  have h₁ : (1-x)^2 ≤ (1-finish j)^2 := by
    have hxl := hx.1
    have hxu := hx.2
    nlinarith
  have h₂ := mul_le_mul h₁ (show 2+x ≤ 3 by linarith [hx.2])
    (show 0 ≤ 2+x by linarith [hx.1]) (sq_nonneg _)
  have h₃ : 1-finish (j+1) = (1-finish j)^2*3/2 := by
    unfold finish
    rw [pow_succ 2 j, pow_mul, ← inv_pow]
    ring
  linarith [c_error x]

theorem cubic_polish (j : ℕ) :
    ∃ p, Feasible (2*(j+1)) p ∧ Moves p (1/2) (finish j) := by
  induction j with
  | zero =>
    refine ⟨cubic,cubic_feasible,cubic_moves (by norm_num) ?_⟩
    intro x hx
    have h₁ : 0 ≤ x - 1/2 := sub_nonneg.mpr hx.1
    have h₂ : 0 ≤ 3 - (x*x + x/2 + 1/4) := by nlinarith [hx.2]
    norm_num [finish,c]
    nlinarith [mul_nonneg h₁ h₂]
  | succ j ih =>
    obtain ⟨p,hp,hm⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨_,hp.comp cubic_feasible,hm.comp (finish_step j)⟩

theorem cubic_final :
    ∃ p, Feasible 70 p ∧ Moves p ((2:ℝ)^13)⁻¹ (1-((2:ℝ)^128)⁻¹) := by
  obtain ⟨p,hp,hm⟩ := raise_half 27
  rw [show grow 27 = 1/2 by norm_num [grow]] at hm
  obtain ⟨q,hq,hn⟩ := cubic_polish 7
  refine ⟨_,hp.comp hq,?_⟩
  have he : 1-((2:ℝ)^128)⁻¹ ≤ finish 7 := by norm_num [finish]
  intro x hx
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hm.comp hn x hx
  exact ⟨⟨he.trans a,b⟩,⟨he.trans c,d⟩⟩

end Amplifier

/-- A fully explicit dyadic gap bound. The final 70 products bring the
positive outputs to `[1-2^(-128),1]` and the negative ones to its mirror. -/
theorem gap_to_sharp (L b : ℕ) {δ : ℝ} (hδ : ((2:ℝ)^L)⁻¹ ≤ δ)
    (hL : L ≤ 12+2^b) :
    ∃ p, Feasible (L-12 + 12*b + b^2/4 + 70) p ∧
      Moves p δ (1-((2:ℝ)^128)⁻¹) := by
  obtain ⟨p,hp,hm⟩ := gap_to_constant L b hδ hL
  obtain ⟨q,hq,hn⟩ := Amplifier.cubic_final
  exact ⟨_,hp.comp hq,hm.comp hn⟩

/-- The ceiling logarithm giving the sharp quadratic overhead coefficient. -/
theorem gap_to_sharp_clog (L : ℕ) {δ : ℝ} (hδ : ((2:ℝ)^L)⁻¹ ≤ δ) :
    let b := Nat.clog 2 (L-12)
    ∃ p, Feasible (L-12 + 12*b + b^2/4 + 70) p ∧
      Moves p δ (1-((2:ℝ)^128)⁻¹) := by
  apply gap_to_sharp L _ hδ
  have := Nat.le_pow_clog (by decide : 1 < 2) (L-12)
  omega

end SignBudget
