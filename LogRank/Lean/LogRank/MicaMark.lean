module

public import LogRank.MicaPieces

/-! On a symmetric tensor every term in the sum of insertions is the same quadratic form. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}

def Sym (x : Tape I n → ℝ) := ∀ e : Equiv.Perm (Fin n), ∀ y : Tape I n, x (y ∘ e) = x y

omit [Fintype I] in
theorem move (A D : Matrix I I ℝ) (e : Equiv.Perm (Fin n)) (b : Fin n)
    (x y : Tape I n) :
    piece A D b (x ∘ e) (y ∘ e) = piece A D (e b) x y := by
  rw [piece,piece,Matrix.of_apply,Matrix.of_apply]
  refine Fintype.prod_equiv e _ _ ?_
  intro i
  simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

theorem mark_same {x : Tape I n → ℝ} (hx : Sym x)
    (A D : Matrix I I ℝ) (i j : Fin n) :
    x ⬝ᵥ (piece A D i *ᵥ x) = x ⬝ᵥ (piece A D j *ᵥ x) := by
  let p := Equiv.swap i j
  let e : Equiv.Perm (Tape I n) :=
    ⟨fun a => a ∘ p, fun a => a ∘ p.symm,
      fun y => by ext; simp,fun y => by ext; simp⟩
  have he : p i = j := Equiv.swap_apply_left _ _
  simp only [dotProduct,mulVec]
  symm
  apply Fintype.sum_equiv e
  intro y
  change x y * _ = x (y ∘ p) * _
  rw [hx p]
  congr 1
  apply Fintype.sum_equiv e
  intro z
  change _ = piece A D i (y ∘ p) (z ∘ p) * x (z ∘ p)
  rw [hx p,move,he]

theorem mark_total {x : Tape I (n+1) → ℝ} (hx : Sym x)
    (A D : Matrix I I ℝ) :
    x ⬝ᵥ (insertOp A D (n+1) *ᵥ x) = ((n:ℝ)+1) * (x ⬝ᵥ (piece A D 0 *ᵥ x)) := by
  rw [by_position,Matrix.sum_mulVec,dotProduct_sum]
  rw [sum_congr rfl (fun i _ => mark_same hx A D i 0)]
  simp

end LogRank.Mica
