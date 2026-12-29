module

public import LogRank.SwapDualSurvive

/-! A tag with one extra coordinate extends a constant row pattern to every row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] {a : X → I → ℝ} {x : X} {A : Finset X}

def tag (a : X → I → ℝ) (A : Finset X) (i : X) : Unit ⊕ I → ℝ :=
  if i ∈ A then cell 1 0 else cell 0 (a i)

theorem unit_tag (ha : ∀ i, a i ⬝ᵥ a i = 1) (A : Finset X) (i : X) :
    tag a A i ⬝ᵥ tag a A i = 1 := by
  by_cases hi : i ∈ A <;> simp [tag,hi,cell_dot,ha]

def gate (u : I → ℝ) : Unit ⊕ I → Matrix I I ℝ :=
  Sum.elim (fun _ => -1) (fun j => -vecMulVec (Pi.single j 1) u)

theorem gate_cost (ha : a x ⬝ᵥ a x = 1) : Budget (gate (a x)) 2 := by
  intro u
  have hv (j : I) : (gate (a x) (.inr j))ᵀ *ᵥ u = -u j • a x := by
    ext l
    simp [gate,mulVec,dotProduct,vecMulVec_apply,Pi.single_apply,mul_comm]
  have hy : (gate (a x) (.inl ()))ᵀ *ᵥ u = -u := by
    rw [gate,Sum.elim_inl,transpose_neg,transpose_one,neg_mulVec,one_mulVec]
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  change ((gate (a x) (.inl ()))ᵀ *ᵥ u) ⬝ᵥ ((gate (a x) (.inl ()))ᵀ *ᵥ u) + _ ≤ _
  simp only [hv,hy,sq_smul,ha,mul_one,neg_dotProduct,dotProduct_neg,neg_neg,neg_sq]
  rw [two_mul]
  exact le_of_eq (congrArg ((u ⬝ᵥ u) + ·) (sum_congr rfl fun _ _ => sq _))

theorem gate_read (ha : ∀ i, a i ⬝ᵥ a i = 1)
    (hx : x ∈ A) (he : ∀ i ∈ A, a i = a x) : Reads a (tag a A) x (gate (a x)) := by
  intro i v
  by_cases hi : i ∈ A
  · simp [tag,hi,hx,he i hi]
  have hv (j : I) :
      (gate (a x) (.inr j) *ᵥ v) ⬝ᵥ a i = -(v ⬝ᵥ a x)*a i j := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose]
    have h₀ : (gate (a x) (.inr j))ᵀ *ᵥ a i = -(a i j) • a x := by
      ext l
      simp [gate,dotProduct,mulVec,vecMulVec_apply,Pi.single_apply,mul_comm]
    rw [h₀,smul_dotProduct,smul_eq_mul,dotProduct_comm v]
    ring
  have hz : (gate (a x) (.inl ()) *ᵥ v) ⬝ᵥ a i = -(v ⬝ᵥ a i) := by
    rw [gate,Sum.elim_inl,neg_mulVec,one_mulVec,neg_dotProduct]
  have he' : (fun j => (gate (a x) j *ᵥ v) ⬝ᵥ a i) =
      cell (-(v ⬝ᵥ a i)) (-(v ⬝ᵥ a x) • a i) := by
    funext j
    cases j with
    | inl j => exact hz
    | inr j => exact hv _
  rw [he',sub_dotProduct,tag,tag,ite_eq_right hi,ite_eq_left hx,cell_dot,cell_dot,
    dotProduct_smul,ha,zero_dotProduct,smul_eq_mul,dotProduct_sub]
  ring

end LogRank.SwapDual
