module

public import LogRank.ColumnCostPair

/-! The two test vectors may depend on both the anchor and the column. There is no charge for the ambient feature dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {f : X → Y → Bool} {a p j u : ℕ}

open Abundant

variable [Fintype I] {C : Matrix X Z ℝ} {U : Matrix X I ℝ}
  {A : Y → Matrix X Z ℝ} {B : Y → Matrix X I ℝ} {G : X → Finset Y}

def Paired (f : X → Y → Bool) (C : Matrix X Z ℝ) (U : Matrix X I ℝ)
    (A : Y → Matrix X Z ℝ) (B : Y → Matrix X I ℝ) (G : X → Finset Y) (k : ℕ) : Prop :=
  (∀ x, C x ⬝ᵥ C x + U x ⬝ᵥ U x ≤ 2) ∧
  (∀ x y, y ∈ G x → A y x ⬝ᵥ A y x + B y x ⬝ᵥ B y x ≤ 2*(k:ℝ) ∧
    1 ≤ (A y*Cᵀ) x x) ∧
  ∀ y x i, (B y*Uᵀ) x i = Paths.signed f i y * (A y*Cᵀ) x i

omit [Fintype X] [Fintype Y] in
theorem pair_table (h : Paired f C U A B G k) (y : Y) :
    (Matrix.of fun x => glue (A y x) (Paths.signed f x y • B y x)) *
    (Matrix.of fun i => glue (C i) (U i))ᵀ = gate f y (A y*Cᵀ) := by
  ext x i
  change glue (A y x) (Paths.signed f x y • B y x) ⬝ᵥ glue (C i) (U i) = _
  rw [pair,smul_dotProduct,smul_eq_mul]
  change ((A y*Cᵀ) x i + Paths.signed f x y * (B y*Uᵀ) x i)/2 = _
  rw [h.2.2]
  cases hi : f i y <;> cases hx : f x y <;> simp [gate,Paths.signed,hx,hi]

theorem from_pairing (h : Paired f C U A B G k)
    (hg : Fintype.card X * Fintype.card Y ≤ 2^q * ∑ x, (G x).card)
    (hr : (∑ y, min (A y*Cᵀ).rank (B y*Uᵀ).rank) ≤ Fintype.card Y * 2^d) :
    Portfolio f q k (d+1) := by
  let z := Matrix.of fun i => glue (C i) (U i)
  let W := fun y => Matrix.of fun x => glue (A y x) (Paths.signed f x y • B y x)
  have he : ∀ y, W y * zᵀ = gate f y (A y*Cᵀ) := pair_table h
  refine ⟨Z ⊕ I,inferInstance,z,W,G,?_,?_,hg,?_⟩
  · intro i
    change glue (C i) (U i) ⬝ᵥ glue (C i) (U i) ≤ 1
    rw [pair]
    linarith only [h.1 i]
  · intro x y hy
    obtain ⟨hu,hx⟩ := h.2.1 x y hy
    rw [he]
    refine ⟨?_,by simpa [gate] using hx,fun i hi => by simp [gate,hi]⟩
    change glue (A y x) (Paths.signed f x y • B y x) ⬝ᵥ
      glue (A y x) (Paths.signed f x y • B y x) ≤ _
    rw [pair,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
      ← sq,sign_square,one_mul]
    linarith only [hu]
  have hh := Nat.mul_le_mul_left 2 hr
  rw [Finset.mul_sum,mul_left_comm,← pow_succ'] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro y _
  rw [he,← signed_rank f y _ _ (h.2.2 y),min_self]
  exact gate_rank _ _ _

end LogRank.ColumnCost
