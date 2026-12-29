module

public import LogRank.VolumeExtract
public import LogRank.Hadamard

/-! Each large patch contains an actual square minor of large order and large absolute determinant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open Subtable
variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {L : ℝ}

def LargeMinor (g : X → Y → Bool) (L : ℝ) :=
  ∃ k : ℕ, L^2 < k ∧ k ≤ (Paths.signed g).rank ∧
    ∃ (x : Fin k ↪ X) (y : Fin k ↪ Y), L^k < |((Paths.signed g).submatrix x y).det|

omit [Fintype X] [Fintype Y] in
theorem side (hk : 0 < k) (x : Fin k ↪ X) (y : Fin k ↪ Y)
    (hl : 0 ≤ L) (hd : L^k < |((Paths.signed f).submatrix x y).det|) :
    L^2 < k := by
  let M := (Paths.signed f).submatrix x y
  let N : Matrix (Fin k) (Fin k) ℝ := 0
  have hm : (∑ i, ∑ j, M i j ^ 2) ≤ (k:ℝ) * k := by
    simp only [M,Matrix.submatrix_apply,sign_square,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,le_refl]
  have he : (∑ i, ∑ j, (M i j-N i j)^2) ≤ (k:ℝ)*k := by simpa [N] using hm
  have ht := weighted_squared_det_bound (q := 0) (ε := 0) hk (by omega)
    hm (by simp [N]) he
  simp only [pow_zero,one_pow,mul_one,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at ht
  have hu := pow_lt_pow_left₀ hd (pow_nonneg hl k) (by decide : 2 ≠ 0)
  rw [← pow_mul,mul_comm k 2,pow_mul] at hu
  exact lt_of_not_ge (fun h => (hu.trans_le ht).not_ge (pow_le_pow_left₀ (by positivity) h _))

omit [Fintype X] [Fintype Y] in
theorem large_of_failure (h : ¬ Minors (Paths.signed f) L) (hl : 0 ≤ L) :
    LargeMinor f L := by
  unfold Minors at h
  push Not at h
  obtain ⟨k,hk,hr,x,y,hd⟩ := h
  exact ⟨k,side hk x y hl hd,hr,x,y,hd⟩

theorem Tough.minor (h : Tough f q (8*L*height (r+1))) (hl : 0 ≤ L)
    (hr : (commMatrix f).rank ≤ r) : LargeMinor f L := by
  have ht := h (Function.Embedding.refl X) (Function.Embedding.refl Y)
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  apply large_of_failure _ hl
  exact fun hm => ht.not_ge (hm.trace hl ((Paths.signed_rank f).trans (Nat.add_le_add_right hr _)))

end LogRank.Volume
