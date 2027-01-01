module

public import LogRank.CanopyEasyClean

/-! Linear inverse-amplitude area loss from the sign-margin extraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

variable {a b : ℕ} {M G : ℝ}

theorem rectangle_margin (h : Canopy.Fit f U T c x y) (hf : (commMatrix f).rank ≤ r)
    (hb : c⁻¹ ≤ (b:ℝ)) :
    ∃ V ⊆ U, ∃ W ⊆ T, ∃ w : Bool, V.Nonempty ∧ W.Nonempty ∧
      U.card*T.card ≤ 2^(SignTest.exponent b (4*(r+1))+2) * (V.card*W.card) ∧
      ∀ i ∈ V, ∀ j ∈ W, f i j = w := by
  have hc := h.pos
  have hb' : 0 < b := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < c⁻¹).trans_le hb)
  obtain ⟨A,ha,D,hd,w,hs,he⟩ := SignTest.inside (f := f) (A := U) (D := T)
    (d := SignTest.exponent b (4*(r+1))) (r := 4*(r+1)) ((margin h hb).extract hb' _)
  have hp : 0 < U.card * T.card := Nat.mul_pos h.row.card_pos h.col.card_pos
  have hm : 0 < A.card*D.card := Nat.pos_of_mul_pos_left (hp.trans_le hs)
  have hn : D.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left hm)
  obtain ⟨V,hv,h₁,hgood⟩ := good_rows hn he
  obtain ⟨W,hw,h₂,hh⟩ := clean_inside hf D w
  have hsize : U.card*T.card ≤ 2^(SignTest.exponent b (4*(r+1))+2)*(V.card*W.card) := by
    rw [pow_add,mul_assoc]
    apply hs.trans
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul h₁ h₂).trans_eq (by ring))
  have hp' : 0 < V.card*W.card := Nat.pos_of_mul_pos_left (hp.trans_le hsize)
  exact ⟨V,hv.trans ha,W,hw.trans hd,w,card_pos.mp (Nat.pos_of_mul_pos_right hp'),
    card_pos.mp (Nat.pos_of_mul_pos_left hp'),hsize,fun i hi => hh i (hgood i hi)⟩

theorem height_rank (hr : r+1 ≤ 2^n) : height (4*(r+1)) ≤ n+4 := by
  have hh : 4*(r+1) ≤ 2^(n+2)+1 := by
    rw [pow_add]
    omega
  exact (height_mono hh).trans (by
    have := SignTest.height_level (n+2)
    omega)

end LogRank.CanopyEasy
