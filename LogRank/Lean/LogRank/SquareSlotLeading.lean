module

public import LogRank.SquareSlotLead

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

theorem sum_energy {I J : Type} [Fintype I] {S : Finset J}
    {v : J → I → ℝ} {c : ℝ} (h : ∀ j ∈ S, en (v j) ≤ c) :
    en (fun x => ∑ j ∈ S, v j x) ≤ (S.card : ℝ)^2 * c := by
  have hc (x : I) : (∑ j ∈ S, v j x)^2 ≤ S.card * ∑ j ∈ S, v j x^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun j => v j x)
  rw [en_sum]
  apply (sum_le_sum fun x _ => hc x).trans
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [en_sum,nsmul_eq_mul] using sum_le_card_nsmul S (fun j => en (v j)) c h

variable {Z : Type} [Fintype Z] {d k s : ℕ} {H : Op Z d} {f : Key Z d → ℝ}

def remainder (s : ℕ) := univ \ top s

theorem remainder_count (hd : s+s ≤ d) : ((remainder s).card : ℝ)^2 ≤ (3^d:ℝ)^2 := by
  have h : (remainder s).card ≤ Fintype.card (Pattern (s+s)) := card_le_univ _
  rw [Pattern.count] at h
  have h' : (remainder s).card ≤ 3^d := h.trans (Nat.pow_le_pow_right (by decide) hd)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h') _

theorem remainder_high {p : Pattern (s+s)} (hp : p ∈ remainder s) :
    s < p.l ∨ s < p.r := by
  have h := p.limits
  have hh := (mem_sdiff.mp hp).2
  simp [top] at hh
  omega

theorem read_lower (hz : ∀ i, H (empty Z d) i = 0) (hf : DegreeLE f k)
    (hd : k+k ≤ d) (hs : s+s ≤ d) {a b : ℝ} (hb : 0 ≤ b)
    (hsq : en (read H (concat f f) (s+s)) ≤ a)
    (hbig : ∀ p : Pattern (s+s), s < p.l ∨ s < p.r → en (raw H p f f) ≤ b) :
    en (read H f s)^2 ≤ 2 * (a+(3^d:ℝ)^2*b) := by
  have h : (fun y => ∑ p ∈ top s, raw H p f f y) =
      read H (concat f f) (s+s) - (fun y => ∑ p ∈ remainder s, raw H p f f y) := by
    funext y
    rw [Pi.sub_apply,read_expansion hz hf hf hd,eq_sub_iff_add_eq,add_comm]
    exact sum_sdiff (subset_univ _)
  have ht := lead_lower H f s
  rw [h] at ht
  refine (ht.trans (en_diff _ _)).trans (mul_le_mul_of_nonneg_left
    (add_le_add hsq ?_) (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (remainder_count hs) hb)
  exact sum_energy fun p hp => hbig p (remainder_high hp)

end LogRank.Square
