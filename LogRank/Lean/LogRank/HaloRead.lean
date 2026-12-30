module

public import LogRank.HaloMap
public import LogRank.HaloFrame
public import LogRank.HaloSource

/-! Conversion of a single pair of kernels into one linear map per column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Real
open scoped Classical
open Matrix LogRankConjecture
variable {X Y I J : Type} {n d r : ℕ} {f : X → Y → Bool}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

structure Reads [Fintype I] [Fintype J] (f : X → Y → Bool)
    (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ) (a : ℝ) : Prop where
  input : ∀ i, z i ⬝ᵥ z i ≤ 1
  output : ∀ i, u i ⬝ᵥ u i = 1
  cost : ∀ y v, (L y *ᵥ v) ⬝ᵥ (L y *ᵥ v) ≤ a * (v ⬝ᵥ v)
  read : ∀ y i, L y *ᵥ z i = Paths.signed f i y • u i

theorem Joint.raw [Fintype X] [DecidableEq X] (h : Joint f E O) :
    ∃ (V : Matrix X (Fin E.rank) ℝ) (W : Matrix X (Fin O.rank) ℝ)
      (T : Y → Matrix (Fin O.rank) (Fin E.rank) ℝ),
      V * Vᵀ = E ∧ W * Wᵀ = O ∧
      (∀ y v, (T y *ᵥ v) ⬝ᵥ (T y *ᵥ v) ≤ v ⬝ᵥ v) ∧
      ∀ y i, T y *ᵥ V i = Paths.signed f i y • W i := by
  obtain ⟨V,hV⟩ := frame h.left
  obtain ⟨W,hW⟩ := frame h.right
  let A (y : Y) : Matrix X (Fin O.rank) ℝ := Matrix.of fun i => Paths.signed f i y • W i
  have he (y : Y) : A y * (A y)ᵀ = signChange f y O := by
    ext i j
    have hA (k : X) : A y k = Paths.signed f k y • W k := rfl
    rw [gram_entry,hA,hA,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← gram_entry,hW]
    rfl
  have hp (y : Y) : ((1 : ℝ) • (V * Vᵀ) - A y * (A y)ᵀ).PosSemidef := by
    rw [one_smul,hV,he]
    exact h.remainder y
  choose T hc ht using fun y => lifting V (A y) zero_le_one (hp y)
  exact ⟨V,W,T,hV,hW,fun y v => (hc y v).trans_eq (one_mul _),ht⟩

theorem adjust [Fintype I] [Fintype J] (V : Matrix X I ℝ) (W : Matrix X J ℝ)
    (T : Y → Matrix J I ℝ) (p : X → ℝ) (ha : 0 < a)
    (hv : ∀ i, V i ⬝ᵥ V i ≤ a * p i)
    (hw : ∀ i, W i ⬝ᵥ W i = p i) (hp : ∀ i, 0 < p i)
    (hc : ∀ y v, (T y *ᵥ v) ⬝ᵥ (T y *ᵥ v) ≤ v ⬝ᵥ v)
    (ht : ∀ y i, T y *ᵥ V i = Paths.signed f i y • W i) :
    Reads f (fun i => (√a * √(p i))⁻¹ • V i) (fun i => (√(p i))⁻¹ • W i)
      (fun y => √a • T y) a := by
  constructor
  · intro i
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, mul_pow, sq_sqrt ha.le, sq_sqrt (hp i).le,
      inv_mul_le_iff₀ (mul_pos ha (hp i)), mul_one]
    exact hv i
  · intro i
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, sq_sqrt (hp i).le, hw, inv_mul_cancel₀ (hp i).ne']
  · intro y v
    rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_self_sqrt ha.le]
    exact mul_le_mul_of_nonneg_left (hc y v) ha.le
  · intro y i
    rw [smul_mulVec, mulVec_smul, ht, ← smul_assoc, smul_eq_mul, mul_inv,
      mul_inv_cancel_left₀ (sqrt_pos.mpr ha).ne', smul_comm]

end LogRank.Halo
