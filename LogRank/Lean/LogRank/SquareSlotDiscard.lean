module

public import LogRank.SquareSlotTail

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d s N : ℕ} {v f : Key Z d → ℝ}
    {X A ε : ℝ}

theorem piece_tail (hv : central v) (hf : en f ≤ 1) (he : 0 < ε)
    (hN : 1 ≤ wt N * ε) (hX : 0 ≤ X) (hA : 0 ≤ A)
    (hx : controlled v f N X) (ha : higher v f N s A) (hd : s+s ≤ d)
    (p : Pattern (s+s)) (hp : s < p.l ∨ s < p.r) (j : ℕ) (hj : j ≤ N) :
    en (raw (stage v j) p f f - rawAt (stage v j) (stage v j) p f) ≤
      64 * fee d * amp j * (ε+X*A) := by
  let b := 16 * fee d * amp j ^ 2 * (ε+X*A)
  let w := fun m => reg m * amp m
  let z := fun m => rawAt (stage v m) (stage v j) p f
  let y := raw (stage v j) p f f
  have hf0 : 0 ≤ fee d := zero_le_one.trans (fee_ge d)
  have hreg := reg_pos N
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : en (y-z N) ≤ b * w N := by
    apply (terminal_piece hv hf j p hd).trans
    have hg : 1 ≤ 16 * (ε+X*A)*amp N := by
      have h1 := hN.trans (mul_le_mul_of_nonneg_right (wt_le_amp N) he.le)
      nlinarith [mul_nonneg (mul_nonneg hX hA) (amp_pos N).le]
    exact (le_mul_of_one_le_right (by positivity) hg).trans_eq (by unfold b w; ring)
  have hs (m : ℕ) (hm : m < N) :
      en (y-z m) ≤ 2*(en (y-z (m+1))+b*w m) := by
    apply (en_tri y (z (m+1)) (z m)).trans
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((inside_piece hv j hx ha hd p hp m hm).trans ?_)) (by norm_num)
    have hregm := reg_pos m
    have hamp := amp_pos m
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he.le) (by positivity)) (by positivity)
  refine (geometric_tail w (fun m => en (y-z m)) hb
    (fun m => mul_pos (reg_pos _) (amp_pos _)) slow_decay hb' hs j hj).trans_eq ?_
  unfold b w
  calc
    _ = 64 * fee d * amp j * (ε+X*A) * (reg j * amp j^2) := by ring
    _ = _ := by rw [reg_amp,mul_one]

theorem discard (hv : central v) (hf : en f ≤ 1) (he : 0 < ε)
    (hN : 1 ≤ wt N * ε) (hX : 0 ≤ X) (hA : 0 ≤ A)
    (hx : controlled v f N X) (ha : higher v f N s A) (hd : s+s ≤ d)
    (p : Pattern (s+s)) (hp : s < p.l ∨ s < p.r) (j : ℕ) (hj : j ≤ N) :
    en (raw (stage v j) p f f) ≤ 130 * fee d * amp j * (ε+X*A) := by
  let z := rawAt (stage v j) (stage v j) p f
  let y := raw (stage v j) p f f
  have hf0 : 0 ≤ fee d := zero_le_one.trans (fee_ge d)
  have hj0 := amp_pos j
  have hh : en z ≤ fee d * amp j * (ε+X*A) := by
    apply (rawAt_direct (stage_probe v j) _ _ _).trans
    rw [mul_assoc (fee d)]
    have hw := pair_bound hx ha hd p hp j hj
    exact mul_le_mul (direct_le hd) (hw.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left he.le) hj0.le)) (mul_nonneg (en_nn _) (en_nn _)) hf0
  have hr := piece_tail hv hf he hN hX hA hx ha hd p hp j hj
  have ht : en y ≤ 2*(en (y-z)+en z) := by
    simpa only [sub_add_cancel] using en_add (y-z) z
  change en (y-z) ≤ _ at hr
  change en y ≤ _
  linarith

end LogRank.Square
