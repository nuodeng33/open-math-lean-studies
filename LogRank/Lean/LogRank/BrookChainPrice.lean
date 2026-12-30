module

public import LogRank.BrookBand
public import LogRank.BrookChainDiagonal

/-! Ordinary and turned bounds, uniform in the intermediate filters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n h : ℕ}

section Ordinary
variable {M : Matrix I (I × I) ℝ} {w : I → ℝ}

theorem chain_cost (hm : Cost M 16) (n : ℕ) : Cost (chain M n) (16^n) := by
  have h : ChainBound 0 M 4 := ChainBound.trivial_frame (by norm_num) (by norm_num; exact hm)
  have hf := (h.repeated n).forward
  rwa [← pow_mul, Nat.mul_comm n 2, pow_mul, show (4:ℝ)^2 = 16 by norm_num] at hf

theorem invChain_cost (hm : Cost M 16) (hw : ∀ i, |w i| ≤ 1) (n : ℕ) :
    Cost (invChain M w n) (64^n) := by
  have h : ChainBound 0 M 4 := ChainBound.trivial_frame (by norm_num) (by norm_num; exact hm)
  have he : ∃ E : Matrix I I ℝ, diagonal w * (0 : Matrix I I ℝ) = (0 : Matrix I I ℝ) * E ∧ Cost E 1 :=
    ⟨1,by simp,ChainBound.identity_cost _⟩
  have hf := (h.inverse (ChainBound.diagonal_cost hw) he n).forward
  rwa [← pow_mul, Nat.mul_comm n 2, pow_mul, show (8:ℝ)^2 = 64 by norm_num] at hf

theorem rawInv_cost (hm : Cost M 16) (hw : ∀ i, |w i| ≤ 1) (n : ℕ) :
    Cost (rawInv M w n) (64^(n+1)) := by
  have h : ChainBound 0 M 4 := ChainBound.trivial_frame (by norm_num) (by norm_num; exact hm)
  have he : ∃ E : Matrix I I ℝ, diagonal w * (0 : Matrix I I ℝ) = (0 : Matrix I I ℝ) * E ∧ Cost E 1 :=
    ⟨1,by simp,ChainBound.identity_cost _⟩
  have hf := (h.raw (ChainBound.diagonal_cost hw) he n).forward
  rwa [← pow_mul, Nat.mul_comm (n+1) 2, pow_mul, show (8:ℝ)^2 = 64 by norm_num] at hf

end Ordinary

open Sobolev
variable {Z : Type} [Fintype Z] {d : ℕ} {v w : Coef Z d}
    {O C D : Op Z d} {a c : ℝ}

theorem changeProduct_bound (hv : central v) :
    ChainBound ((Q v)ᵀ * kernel v) (changeProduct (Q v)) 4 := by
  refine ⟨by norm_num, by norm_num; exact changeProduct_cost (Q_right _),
    Sobolev.join Z d * kronecker (Exchange.support Z d * Q v) (1 : Op Z d), ?_, ?_⟩
  · have he : ((Q v)ᵀ * kernel v)ᵀ * changeProduct (Q v) =
        (kernel v)ᵀ * product Z d * kronecker (Q v) (Q v) := by
      rw [transpose_mul, transpose_transpose, changeProduct, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (Q v), Q_left, Matrix.mul_one]
    rw [he, weighted_turn hv (C := (1 : Op Z d)) (Matrix.mul_one _).symm,
      ← Matrix.mul_assoc]
  · have hs := (Exchange.support_short Z d).comp (cost_one (Q_short v)) zero_le_one
    have hid : Cost (1 : Op Z d) 1 := by intro x; rw [one_mulVec,one_mul]
    have ht := join_cost.comp (hs.kron hid (by norm_num)) (by norm_num)
    exact ht.weaken (by norm_num)

theorem ChainBound.pass_kernel (v : Coef Z d) (hw : ∀ i, |w i| ≤ 1) :
    ∃ E : Op Z d,
      @diagonal (Key Z d) ℝ (fun x y => Classical.propDecidable (x = y)) _ w *
        ((Q v)ᵀ * kernel v) = ((Q v)ᵀ * kernel v) * E ∧ Cost E 1 := by
  apply ChainBound.pass_diagonal _ (Arc.Sharp.axis (kernel v)).nn hw
  refine (kernel_rows v).trans ?_
  congr 1
  exact Subsingleton.elim _ _

theorem ChainBound.turn_cost {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix (Key Z d) (Key Z d × J) ℝ} {s : ℝ}
    (h : ChainBound ((Q v)ᵀ * kernel v) A s) (ho : Oᵀ = (Q v)ᵀ * kernel v * C)
    (ha : Cost (Dᵀ * ((Q v)ᵀ * kernel v)) a)
    (hc : Cost C c) (han : 0 ≤ a) :
    Cost (Exchange.turn (O * A * kronecker D (1 : Matrix J J ℝ))) (a*s^2*c) := by
  have ht := h.turn ho ha hc han
  rw [Subsingleton.elim (fun x y : J => Classical.propDecidable (x = y))
    (inferInstance : DecidableEq J)] at ht
  exact ht

theorem invChain_bound (hv : central v) (hw : ∀ i, |w i| ≤ 1) (n : ℕ) :
    ChainBound ((Q v)ᵀ * kernel v) (invChain (changeProduct (Q v)) w n) (8^n) :=
  (changeProduct_bound hv).inverse (ChainBound.diagonal_cost hw)
    (ChainBound.pass_kernel v hw) n

theorem rawInv_bound (hv : central v) (hw : ∀ i, |w i| ≤ 1) (n : ℕ) :
    ChainBound ((Q v)ᵀ * kernel v) (rawInv (changeProduct (Q v)) w n) (8^(n+1)) :=
  (changeProduct_bound hv).raw (ChainBound.diagonal_cost hw)
    (ChainBound.pass_kernel v hw) n

theorem chain_turn (hv : central v) (n : ℕ)
    (ho : Oᵀ = (Q v)ᵀ * kernel v * C)
    (ha : Cost (Dᵀ * ((Q v)ᵀ * kernel v)) a)
    (hc : Cost C c) (han : 0 ≤ a) :
    Cost (Exchange.turn (O * chain (changeProduct (Q v)) n *
        kronecker D (1 : Matrix (Tape (Key Z d) n) (Tape (Key Z d) n) ℝ)))
      (a*16^n*c) := by
  have h := ((changeProduct_bound hv).repeated n).turn_cost ho ha hc han
  rwa [← pow_mul, Nat.mul_comm n 2, pow_mul, show (4:ℝ)^2 = 16 by norm_num] at h

theorem invChain_turn (hv : central v) (hw : ∀ i, |w i| ≤ 1) (n : ℕ)
    (ho : Oᵀ = (Q v)ᵀ * kernel v * C)
    (ha : Cost (Dᵀ * ((Q v)ᵀ * kernel v)) a)
    (hc : Cost C c) (han : 0 ≤ a) :
    Cost (Exchange.turn (O * invChain (changeProduct (Q v)) w n *
        kronecker D (1 : Matrix (Tape (Key Z d) n) (Tape (Key Z d) n) ℝ)))
      (a*64^n*c) := by
  have h := (invChain_bound hv hw n).turn_cost ho ha hc han
  rwa [← pow_mul, Nat.mul_comm n 2, pow_mul, show (8:ℝ)^2 = 64 by norm_num] at h

theorem rawInv_turn (hv : central v) (hw : ∀ i, |w i| ≤ 1) (n : ℕ)
    (ho : Oᵀ = (Q v)ᵀ * kernel v * C)
    (ha : Cost (Dᵀ * ((Q v)ᵀ * kernel v)) a)
    (hc : Cost C c) (han : 0 ≤ a) :
    Cost (Exchange.turn (O * rawInv (changeProduct (Q v)) w n *
        kronecker D (1 : Matrix (Tape (Key Z d) (n+1)) (Tape (Key Z d) (n+1)) ℝ)))
      (a*64^(n+1)*c) := by
  have h := (rawInv_bound hv hw n).turn_cost ho ha hc han
  rwa [← pow_mul, Nat.mul_comm (n+1) 2, pow_mul, show (8:ℝ)^2 = 64 by norm_num] at h

end LogRank.Square.Fast.Brook
