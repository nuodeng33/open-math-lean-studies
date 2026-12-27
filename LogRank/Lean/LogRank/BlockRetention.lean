module

public import LogRank.CombinedCriterion

/-! Rank on an arbitrary rectangle from two uniform strip inequalities.
The row and column sets need not coincide. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open Unified LogRank.Positive Exceptional Finset
variable {I X Y : Type} [Fintype I] {g : I → I → Bool} {H b : ℕ}

theorem rank_box (h : Guard g H) (hs : Function.swap g = g)
    (S T : Finset I) (hu : Fintype.card I ≤ 2^(price H)*S.card)
    (hv : Fintype.card I ≤ 2^(price H)*T.card) :
    2*budget H*(bitMatrix g).rank ≤ 2*budget H*(bitMatrix (block g S T)).rank +
      (bitMatrix g).rank := by
  have hx := h.keep S hu
  have hy := h.keep T hv
  have he : (bitMatrix (strip g S)).rank+(bitMatrix (strip g T)).rank ≤
      (bitMatrix g).rank + (bitMatrix (block g S T)).rank := by
    have ha := rank_cross (bitMatrix g) (Subtype.val : ↥S → I) (Subtype.val : ↥T → I)
    have ht : (bitMatrix (strip g T)).rank =
        ((bitMatrix g).submatrix id (Subtype.val : ↥T → I)).rank := by
      rw [← Matrix.rank_transpose ((bitMatrix g).submatrix id (Subtype.val : ↥T → I))]
      change _ = (bitMatrix (strip (Function.swap g) T)).rank
      rw [hs]
    rw [ht]
    exact ha
  nlinarith only [hx,hy,Nat.mul_le_mul_left (4*budget H) he]

theorem big_box (h : Guard g H) (hs : Function.swap g = g)
    (S T : Finset I) (hu : Fintype.card I ≤ 2^(price H)*S.card)
    (hv : Fintype.card I ≤ 2^(price H)*T.card) :
    ((bitMatrix g).rank+1)/2 < (bitMatrix (block g S T)).rank := by
  have he := rank_box h hs S T hu hv
  have hz := h.large
  have hk := h.pos.trans_le h.limit
  have hb : 2 ≤ budget H := by
    have := pow_pos h.pos 2
    unfold budget
    omega
  by_contra! hn
  have ht : 2*(bitMatrix (block g S T)).rank ≤ (bitMatrix g).rank+1 := by omega
  nlinarith only [Nat.mul_le_mul_left (budget H) ht,he,
    Nat.mul_le_mul_right (bitMatrix g).rank hb, h.rank, hz,
    Nat.mul_le_mul hb hz]

omit [Fintype I] in
theorem ambient_strip (f : X → Y → Bool) {S : Finset X} (T : Finset Y) (A : Finset ↥S) :
    (bitMatrix (block f (ambient A) T)).rank ≤
      (bitMatrix (strip (block f S T) A)).rank := by
  let l (x : ↥(ambient A)) : ↥A :=
    ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
  have he (x : ↥(ambient A)) : (l x).val.val = x.val :=
    (mem_ambient.mp x.property).choose_spec.2
  have ht : block f (ambient A) T = fun x y => strip (block f S T) A (l x) y := by
    funext x y
    simp only [block,strip,he]
  rw [ht]
  exact Matrix.rank_submatrix_le (bitMatrix (strip (block f S T) A)) l id

end LogRank.Coupling
