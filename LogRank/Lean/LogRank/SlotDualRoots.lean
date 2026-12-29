module

public import LogRank.SlotDualError

/-! Choose polar factors separately, so the resulting trace probe controls arbitrary perturbations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t ε Γ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype D]
  {a : X → D → ℝ} {b₀ : Y → D → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}
  {L : Matrix (D × I) X ℝ} {H : Matrix I X ℝ}
  {N : Matrix (D × J) Y ℝ} {B : Matrix J Y ℝ}
open SlotMix

structure Root (P : Matrix X I ℝ) (H : Matrix I X ℝ) : Prop where
  polar : PolarTest Hᵀ
  positive : (H * batch P).PosSemidef
  square : H * batch P * (H * batch P) = density P

theorem chooseRoot (P : Matrix X I ℝ) :
    ∃ H : Matrix I X ℝ, Root P H := by
  obtain ⟨H,hh,he⟩ := SlotMove.factor (batch P) (root_pos P)
    ((spectrum P).rt_sq.trans (batch_eq P).symm)
  exact ⟨H,hh,he.symm ▸ root_pos P,by rw [he,(spectrum P).rt_sq]⟩

theorem pair_left (hl : Root (signal a P) L) (hb : Root Q B) :
    let R := (L ⊗ₖ B) * batch (left a P Q)
    R.PosSemidef ∧ R * R = density (left a P Q) := by
  simp only [left,batch_kron,← Matrix.mul_kronecker_mul]
  exact ⟨hl.positive.kronecker hb.positive,by rw [hl.square,hb.square,SlotMix.kronecker]⟩

omit [Fintype I] [Fintype J] [Fintype D] in
theorem batch_right (b₀ : Y → D → ℝ) (P : Matrix X I ℝ) (Q : Matrix Y J ℝ) :
    batch (right b₀ P Q) =
    (batch (left b₀ Q P)).submatrix (Equiv.prodComm X Y) (perm D I J) := by
  rw [batch,batch,Fintype.card_congr (Equiv.prodComm X Y)]
  rfl

theorem pair_right (hn : Root (signal b₀ Q) N) (hh : Root P H) :
    let R := fast H N * batch (right b₀ P Q)
    R.PosSemidef ∧ R * R = density (right b₀ P Q) := by
  have hp := pair_left hn hh
  dsimp only at hp ⊢
  rw [fast,batch_right,submatrix_mul_equiv]
  refine ⟨hp.1.submatrix _,?_⟩
  rw [submatrix_mul_equiv,hp.2,left,SlotMix.kronecker,opposite]

end LogRank.SlotDual
