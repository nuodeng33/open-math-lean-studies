import ParitySteps
/-! Exhaustive sign alternatives at the balanced finite endpoint when it
is tied at both the test point and a training point. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset
attribute [local irreducible] positive negative positives negatives live

private theorem nonneg_vanish {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 0) (i : ι) : f i = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun a _ => h a)).mp hs _ (mem_univ i)

theorem balanced_no_negative {u : Hidden} (h : balanced u)
    (hn : ¬ (negatives u).Nonempty) : ∀ i : Site, g u i ≤ 0 := by
  let d := fun i : Site => weight eps i * label i * max (g u i) 0
  have hx (i : Site) (hp : c i < p i) : g u i ≤ 0 := by
    by_contra! hi
    exact hn ⟨i,(memN (i:=i) (u:=u)).mpr ⟨hi,hp⟩⟩
  have hd (i : Site) : 0 ≤ d i := by
    unfold d
    rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with hp|hp
    · rw [label,if_pos hp,mul_one]
      exact mul_nonneg (weight_pos input.2.2.1 input.2.2.2.1.le i).le (le_max_right _ _)
    · rw [max_eq_right (hx i hp),mul_zero]
  intro i
  rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with hp|hp
  · by_contra! hi
    have he := nonneg_vanish d hd h i
    unfold d at he
    rw [label,if_pos hp,mul_one,max_eq_left hi.le] at he
    exact (mul_pos (weight_pos input.2.2.1 input.2.2.2.1.le i) hi).ne' he
  · exact hx i hp

def OnlyNegative (u : Hidden) := ∀ i : Site, p i < c i → g u i < 0
def OnlyPositive (u : Hidden) := ∀ i : Site, c i < p i → g u i < 0
def Down (u : Hidden) := u.2.1 < 0 ∧ u.2.2 < u.2.1 ∧ u.1 + 414*u.2.2 < 0 ∧
  (negatives u).Nonempty

theorem tied_classification {u : Hidden} (hx : gate u (probe L) = 0)
    (ht : ∃ i : Site, g u i = 0) (h : balanced u) :
    u = 0 ∨ OnlyNegative u ∨ OnlyPositive u ∨ Down u := by
  have hx' := hx
  rw [input.2.2.2.2] at hx'
  simp only [gate,mul_zero,add_zero] at hx'
  rcases lt_trichotomy u.2.1 0 with hp|hp|hp
  · have hc : u.2.2 < u.2.1 := by
      by_contra! hh
      exact mirror_balance_obstruction hh (by linarith) h
    by_cases hn : (negatives u).Nonempty
    · exact .inr (.inr (.inr ⟨hp,hc,by linarith,hn⟩))
    right; right; left
    intro i hi
    obtain ⟨j,⟨hjp,hjc⟩,_⟩ := encoding_bijective 0 (c i) (Nat.zero_le L)
      (encoded i).2.1 (encoded i).2.2.1 (Nat.ne_of_lt (encoded i).2.1)
    have hh := balanced_no_negative h hn j
    have hp0 : (0:ℝ) < p i := by exact_mod_cast (lt_trans (encoded i).2.1 hi)
    simp only [g,gate,x,hjp,hjc,Nat.cast_zero,mul_zero,add_zero] at hh ⊢
    linarith [mul_neg_of_neg_of_pos hp hp0]
  · left
    obtain ⟨i,hi⟩ := ht
    have h0 : u.1 = 0 := by rw [hp] at hx'; linarith
    have hc : (0:ℝ) < c i := by exact_mod_cast (encoded i).2.1
    simp only [g,gate,x,h0,hp,zero_mul,zero_add] at hi
    have he := (mul_eq_zero.mp hi).resolve_right hc.ne'
    exact Prod.ext h0 (Prod.ext hp he)
  · right; left
    have hc : u.2.2 < 0 := by
      by_contra! hh
      exact no_upward_balance hp hh hx.ge h
    have hall := positive_price_tied_endpoint hp hx ht h
    obtain ⟨j,⟨hjp,hjc⟩,_⟩ := encoding_bijective L 1 le_rfl le_rfl (by decide) (by decide)
    have hh := hall j
    intro i hi
    have hpp := mul_lt_mul_of_pos_left
      (show (p i:ℝ) < L by exact_mod_cast hi.trans_le (encoded i).2.2.1) hp
    have hcc := mul_le_mul_of_nonpos_left (show (1:ℝ) ≤ c i by exact_mod_cast (encoded i).2.1) hc.le
    simp only [g,gate,x,hjp,hjc,Nat.cast_one,mul_one] at hh ⊢
    linarith

end MAIS.CoinLine.Parity
