module

public import LogRank.BestVolume

/-! A small power space forces error at most 1/(2d) at a cost
linear in the degree and the base of the power bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {l B d : ℕ} {S : Finset X} {T : Finset Y}

omit [Fintype X] [Fintype Y] in
theorem to_sparse (hd : 0 < d) (hs : S.Nonempty) (ht : T.Nonempty)
    (he : rate f b S T ≤ 2*floorRate d) :
    SparsePhase.SparseAt (block f S T) b d := by
  have hp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have hq : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
  rw [rate,floorRate,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)] at he
  have hh : (2:ℝ)*d*(misses f S T b:ℝ) ≤ (S.card:ℝ)*T.card := by
    linarith only [he]
  rw [SparsePhase.SparseAt,SparsePhase.count_inside,Fintype.card_coe,Fintype.card_coe]
  exact_mod_cast hh

theorem start [Nonempty X] [Nonempty Y] (hb : 0 < B) (hl : 0 < l)
    (hf : hilbert f l ≤ B^(l*2)) (hd : 0 < d) (hm : SparsePhase.SparseAt f b 1) :
    ∃ (S : Finset X) (T : Finset Y), Fintype.card X*Fintype.card Y ≤
      (4*d)^(2048*(B*l))*(S.card*T.card) ∧ SparsePhase.SparseAt (block f S T) b d := by
  let a := exponent (256*B) (l*2)
  have hε : 0 < floorRate d := by unfold floorRate; positivity
  obtain ⟨S,T,h⟩ := select f b hε a
  have he : a = 2048*(B*l) := by unfold a exponent; ring
  obtain ⟨ha,hu⟩ := h.large (by rw [he]; positivity) hd hm
  have hp := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le ha)
  have hs := card_pos.mp (Nat.pos_of_mul_pos_right hp)
  have ht := card_pos.mp (Nat.pos_of_mul_pos_left hp)
  let _ := hs.to_subtype
  let _ := ht.to_subtype
  refine ⟨S,T,by rwa [← he],to_sparse hd hs ht ?_⟩
  by_contra! hh
  have hz := h.calibrated hε hh.le hu
  exact (hz.exceeds hb hl).not_ge
    ((hilbert_pull (f := f) (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y) l).trans hf)

end LogRank.Correlation
