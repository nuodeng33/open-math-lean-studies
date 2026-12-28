module

public import LogRank.TwistNorm

/-! The equal-answer mask costs a single extra affine coordinate
on top of the real bit rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


theorem dot_keep (f : X → Y → Bool) :
    ∃ (Z : Type) (_hZ : Fintype Z) (a : X → Z → ℝ) (c : X × Y → Z → ℝ),
    Fintype.card Z ≤ (bitMatrix f).rank + 1 ∧
    ∀ i x y, (a i ⬝ᵥ c (x,y)) = if f i y = f x y then (1:ℝ) else 0 := by
  obtain ⟨n,hn,B,C,h,_,_⟩ := nuclear_factors (bitMatrix f)
  let a (i : X) : Option (Fin n) → ℝ := fun j => j.elim 1 (B i)
  let c (p : X × Y) : Option (Fin n) → ℝ := fun j =>
    if f p.1 p.2 then j.elim 0 (C.col p.2) else j.elim 1 (-C.col p.2)
  refine ⟨Option (Fin n),inferInstance,a,c,by simpa using hn,?_⟩
  intro i x y
  have hb : ∑ j, B i j * C j y = if f i y then 1 else 0 := by
    rw [← Matrix.mul_apply,← h,bitMatrix_apply]
  rw [dotProduct,Fintype.sum_option]
  cases hy : f x y <;> cases hi : f i y <;>
    simp [a,c,hy,Matrix.col,hi] at hb ⊢ <;> simp [hb]

theorem keep_rank (f : X → Y → Bool) (q : Y → ℝ) (A : Matrix X X ℝ) :
    (keep f q A).rank ≤ ((bitMatrix f).rank + 1)*A.rank := by
  obtain ⟨Z,hZ,a,c,hd,he⟩ := dot_keep f
  obtain ⟨n,hn,B,C,h,_,_⟩ := nuclear_factors A
  let U : Matrix X (Z × Fin n) ℝ := Matrix.of fun i j => a i j.1 * B i j.2
  let V : Matrix (Z × Fin n) (X × Y) ℝ :=
    Matrix.of fun j p => c p j.1 * (q p.2 * C j.2 p.1)
  have hx : keep f q A = U*V := by
    ext i ⟨x,y⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    change (if f i y = f x y then q y * A i x else 0) = _
    calc
      _ = (a i ⬝ᵥ c (x,y)) * (q y * A i x) := by rw [he]; split <;> simp
      _ = _ := by
        rw [h,Matrix.mul_apply,Finset.mul_sum,dotProduct,Finset.sum_mul_sum]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro k _
        simp only [U,V,of_apply]
        ring
  rw [hx]
  exact (rank_mul_le_left U V).trans ((rank_le_card_width U).trans (by
    rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_le_mul hd hn))

end LogRank.Angle
