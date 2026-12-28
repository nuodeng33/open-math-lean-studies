module

public import SignBudget.FourUpper
public import SignBudget.Subthreshold
public import SignBudget.DegreeBound
public import SignBudget.LaggedGap

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

namespace Rate

variable {δ ε : ℝ} {m : ℕ}

theorem gain_upper (m : ℕ) (hd : 0 < δ) (h1 : δ < 1) :
    1 - E m δ ≤ 2 * δ * 2^m := by
  let q := (1-δ)/(1+δ)
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have ho : q ≤ 1 := (div_le_one (by linarith : 0 < 1+δ)).mpr (by linarith)
  have ha : 1-2*δ ≤ q := (le_div_iff₀ (by linarith : 0 < 1+δ)).mpr (by nlinarith)
  have he : q^(2^m : ℕ) ≤ E m δ := by
    by_cases h : m = 0
    · subst m; exact degree_lower 0 hd h1
    · exact (pow_le_pow_of_le_one hq.le ho (Nat.sub_le _ _)).trans
        (degree_lower_pos (Nat.pos_of_ne_zero h) hd h1)
  have hb := one_add_mul_sub_le_pow (by linarith : -1 ≤ q) ((2:ℕ)^m)
  push_cast at hb
  nlinarith [mul_le_mul_of_nonneg_left ha (pow_pos (by norm_num : (0:ℝ)<2) m).le]

theorem rescale {p : Poly} (hp : Feasible m p) (he : Fits p δ ε) :
    ∃ q, Feasible m q ∧ Moves q δ (1-2*ε) := by
  have h := he.1
  have h₁ : 0 < 1+ε := by linarith
  obtain ⟨S,hS,hp⟩ := hp
  refine ⟨C ((1+ε)⁻¹)*p,⟨S,hS,scale _ hp⟩,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := he.2 x hx
  rw [abs_le] at a b
  simp only [eval_mul,eval_C, ← neg_div, ← div_eq_inv_mul]
  constructor <;> constructor
  · rw [le_div_iff₀ h₁]; nlinarith
  · rw [div_le_one h₁]; linarith
  · rw [le_div_iff₀ h₁]; nlinarith
  · rw [div_le_one h₁]; linarith

def target (j : ℕ) := ((2:ℝ)^(126*7^j+2 : ℕ))⁻¹

private theorem next_target (j : ℕ) :
    128 * target j ^ 7 ≤ target (j+1) := by
  have h : 128 = (2:ℝ)^7 := by norm_num
  unfold target
  rw [h,inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ (by positivity), ← pow_add]
  have eq : 7 + (126 * 7^(j+1) + 2) ≤ (126 * 7^j + 2)*7 := by
    rw [pow_succ]; omega
  exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) eq) (by simp)

theorem polish_step (j : ℕ) :
    ∃ p, Feasible 4 p ∧ Moves p (1-target j) (1-target (j+1)) := by
  have ht : target j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hz : 0 ≤ target j := by unfold target; positivity
  obtain ⟨p,hp,h⟩ := Four.upper_witness
  obtain ⟨q,hq,hm⟩ := rescale hp (h (1-target j) (by linarith) (by linarith))
  rw [sub_sub_cancel] at hm
  refine ⟨q,hq,?_⟩
  intro x hx
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hm x hx
  exact ⟨⟨by linarith [next_target j],b⟩,⟨by linarith [next_target j],d⟩⟩

def delay (L : ℕ) :=
  Nat.clog 2 (16*(4*Nat.clog 2 (L+1)+18)^2)

def cost (L : ℕ) : ℕ := L + 4*(delay L)^2 + 57*delay L + 124

theorem witness (L j : ℕ) (hd : ((2:ℝ)^L)⁻¹ ≤ δ) :
    ∃ p, Feasible (cost L + 4*j) p ∧ Moves p δ (1-target j) := by
  induction j with
  | zero =>
    obtain ⟨p,hp,h⟩ := gap_lagged_clog L hd
    obtain ⟨q,hq,h'⟩ := Amplifier.cubic_final
    have he := h.comp (h'.restrict (by norm_num : ((2:ℝ)^13)⁻¹ ≤ ((2:ℝ)^9)⁻¹))
    refine ⟨_, (hp.comp hq).mono ?_, he⟩
    unfold cost delay
    omega
  | succ j ih =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,h'⟩ := polish_step j
    rw [Nat.mul_succ,← add_assoc]
    exact ⟨_,hp.comp hq,h.comp h'⟩

theorem high_precision (L j : ℕ) (hd : ((2:ℝ)^L)⁻¹ ≤ δ)
    (hm : cost L + 4*j ≤ m) : E m δ ≤ target j := by
  obtain ⟨p,hp,h⟩ := witness L j hd
  have ht : 0 ≤ target j := by unfold target; positivity
  have he := h.fits (by linarith)
  rw [sub_sub_cancel] at he
  exact E_le (hp.mono hm) he

end Rate
end SignBudget
