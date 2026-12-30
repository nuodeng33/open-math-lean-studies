module

public import LogRank.TorchBill

/-! Multiply an arbitrary test by an exact low-cost column. This kills
the same-color rows without projecting the test itself. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Torch

open Finset Matrix LogRankConjecture Angle Compression Real

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {n r m : ℕ} {a t c : ℝ} {z : X → Z → ℝ} {x : X} {f : X → Y → Bool} {w : Bool}
    {F : Matrix X I ℝ} {V : Y → I → ℝ} {A : X → Matrix X I ℝ}
variable {K L : Matrix X X ℝ}

theorem masked_form (hK : K.PosSemidef) (hL : L.PosSemidef) (u b : X → ℝ) :
    let v := fun i => u i * (L *ᵥ b) i
    v ⬝ᵥ K *ᵥ v ≤ (u ⬝ᵥ (L.hadamard K) *ᵥ u) * (b ⬝ᵥ L *ᵥ b) := by
  intro v
  obtain ⟨W,hW⟩ := rep_pos hK
  have he (j) : (W *ᵥ v) j = (fun i => u i * W j i) ⬝ᵥ L *ᵥ b := by
    change (W j ⬝ᵥ v) = _
    simp only [dotProduct,v]
    exact sum_congr rfl fun _ _ => by ring
  rw [joint_form hW L u,Finset.sum_mul]
  rw [← show Wᵀ*W=K from hW,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose]
  rw [dotProduct]
  simp only [he,← sq]
  exact sum_le_sum fun j _ => form_cs hL _ _

theorem separated_form {s : X → ℝ} {b : X → ℝ}
    (hs : Separates K x s c) (hL : L.PosSemidef)
    (hz : ∀ i, s i = s x → (L *ᵥ b) i = 0) (u : X → ℝ) :
    (1+4*c) * (u ⬝ᵥ (fun i => (L *ᵥ b) i * K i x))^2 ≤
      (u ⬝ᵥ (L.hadamard K) *ᵥ u) * (b ⬝ᵥ L *ᵥ b) := by
  let v := fun i => u i * (L *ᵥ b) i
  have hv (i) (hi : s i = s x) : v i = 0 := by simp only [v,hz i hi,mul_zero]
  have hh : u ⬝ᵥ (fun i => (L *ᵥ b) i * K i x) = v ⬝ᵥ K.col x := by
    simp only [dotProduct,col_apply,v,mul_assoc]
  rw [hh]
  exact (hs.2.2 v hv).trans (masked_form hs.2.1 hL u b)

end LogRank.Torch
