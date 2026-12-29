module

public import LogRank.StatePickKernel

/-! For a Gaussian kernel the covariance test uses one finite subspace on the whole table. Its precision is absolute. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Abundant
variable {a p j : ℕ} {f : X → Y → Bool} {z : Matrix X Z ℝ} {S T U : Finset X}

variable {u : ℕ} {P : X → Finset Y} {w : X → Z → ℝ}

omit [Fintype Y] in
theorem gaussian (ht : 0 ≤ t) (hd : 0 < d) (hx : ∀ i, 32*t*(w i ⬝ᵥ w i) ≤ d)
    (hr : (Fintype.card Z+1)^d ≤ 2^h) (hc : 1 ≤ 4*c)
    (hp : ∀ x y, y ∈ P x → Separates (kernel t w) x (fun i => signedBit (f i y)) c) :
    ∃ z : Matrix X X ℝ, (∀ i, z i ⬝ᵥ z i ≤ 1) ∧ z.rank ≤ 2^h ∧ Tests f z P 2 := by
  let L := projectorGram (fun _ => 1) w t d
  have hh : (kernel t w - L).PosSemidef := by
    have he : squareAt (fun _ => 1) (kernel t w) = kernel t w := by
      ext i j; simp [squareAt]
    rw [← he]
    exact projector_lower _ _ ht d
  have hl : L.PosSemidef := (outer _).hadamard (trunc_pos (base_psd ht w) d)
  refine of_kernel (kernel_pos ht _) hl hh (fun i => g_diag _ _) ?_
    ((projector_rank _ _ _ _).trans hr) hc hp
  intro i
  rw [Matrix.sub_apply,show kernel t w i i = 1 from g_diag _ _]
  unfold L
  rw [projector_diag (fun _ => zero_le_one),one_mul]
  have h₀ := TraceCover.loss_bound (mul_nonneg ht (nn (w i))) le_rfl d
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0:ℝ) < d)
  linarith only [h₀,hx i]

omit [Fintype Y] in
theorem masks (hu : 0 < u) (hd : 0 < d) (hx : ∀ i, 160*(u:ℝ)*(w i ⬝ᵥ w i) ≤ d)
    (hr : (Fintype.card Z+1)^d ≤ 2^h)
    (hp : ∀ x y, y ∈ P x → Cheap u f w x y) :
    ∃ z : Matrix X X ℝ, (∀ i, z i ⬝ᵥ z i ≤ 1) ∧ z.rank ≤ 2^h ∧ Tests f z P 2 := by
  apply gaussian (t := (↑(5*u):ℝ)*1) (w := w) (c := repeated (5*u) (4*(u:ℝ))⁻¹)
    (by positivity) hd _ hr
  · unfold repeated
    linarith only [rep_cost hu]
  · intro x y hh
    exact ((hp x y hh).cert hu |>.separates zero_le_one).times _
  intro i
  push_cast
  linarith only [hx i]

end LogRank.StatePick
