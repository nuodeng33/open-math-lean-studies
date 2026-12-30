module

public import LogRank.TorchChart

/-! Append the rank coordinates with scale 1/n. The original indicator
remains a linear readout and the row energy increases by at most one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Torch

open Finset Matrix LogRankConjecture Angle Compression Real

open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {n r m : ℕ} {a t c : ℝ} {z : X → Z → ℝ} {x : X} {f : X → Y → Bool} {w : Bool}
    {F : Matrix X I ℝ} {V : Y → I → ℝ} {A : X → Matrix X I ℝ}

def extend (z : X → Z → ℝ) (F : Matrix X I ℝ) (n : ℕ) (i : X) : Z ⊕ I → ℝ :=
  Sum.elim (z i) (fun j => F i j / n)

def reader (Z I : Type) (n : ℕ) : Matrix (Z ⊕ I) I ℝ :=
  Matrix.of (Sum.elim (fun _ _ => 0) (fun i j => if i = j then (n:ℝ) else 0))

omit [Fintype X] in
theorem energy (hn : 2 ≤ n) (hf : ∀ i, en (F i) ≤ n) (i : X) :
    en (extend z F n i) ≤ en (z i)+1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [en_sum,Fintype.sum_sum_type,en_sum]
  simp only [extend,Sum.elim_inl,Sum.elim_inr,div_pow,← Finset.sum_div]
  apply add_le_add le_rfl
  rw [← en_sum]
  exact div_le_one_of_le₀ ((hf i).trans (le_self_pow₀ h (by decide))) (sq_nonneg _)

omit [Fintype X] in
theorem read (hn : 2 ≤ n) (z : X → Z → ℝ) (F : Matrix X I ℝ) :
    Matrix.of (extend z F n) * reader Z I n = F := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type,extend,reader,hp.ne']

theorem read_energy (Z : Type) [Fintype Z] (v : I → ℝ) (n : ℕ) :
    en (reader Z I n *ᵥ v) = (n:ℝ)^2 * en v := by
  rw [en_sum,en_sum,Fintype.sum_sum_type,Finset.mul_sum]
  simp [reader,mulVec,dotProduct,mul_pow]

omit [Fintype X] in
theorem kernel_extend (z : X → Z → ℝ) (F : Matrix X I ℝ) (n : ℕ) (t : ℝ) :
    kernel t (extend z F n) =
      (kernel t z).hadamard (kernel t (fun i j => F i j / n)) := by
  ext i j
  simp only [kernel,of_apply,gauss,hadamard_apply,dotProduct,Pi.sub_apply]
  rw [Fintype.sum_sum_type,mul_add,exp_add]
  rfl

theorem separated {s : X → ℝ} (hs : Separates (kernel t z) x s c)
    (ht : 0 ≤ t) (F : Matrix X I ℝ) (n : ℕ) :
    Separates (kernel t (extend z F n)) x s c := by
  rw [kernel_extend]
  have hh := hs.product (Separates.baseline (kernel_pos ht (fun i j => F i j / n))
    (x := x) (g_diag _ _) s)
  simpa only [mix,mul_zero,add_zero,zero_mul] using hh

end LogRank.Torch
