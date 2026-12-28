module

public import LogRank.KernelTransport

/-! Use a single tensor product of two real Gaussian feature
spaces at both scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}

variable {W : Matrix J X ℝ} {R : Matrix Y ((X × X) ⊕ X) ℝ}

def frame (W : Matrix J X ℝ) (R : Matrix Y ((X × X) ⊕ X) ℝ)
    (v : X → ((X × X) ⊕ X)) : Matrix (J × Y) X ℝ :=
  Matrix.of fun p i => W p.1 i * R p.2 (v i)

def same (x : X) (_ : X) : (X × X) ⊕ X := Sum.inr x
def move (x i : X) : (X × X) ⊕ X := Sum.inl (x,i)

omit [Fintype X] in
theorem frame_entry (hw : repr (kernel b z) W)
    (hr : repr (kernel (a-b) (tags a b z)) R)
    (v w : X → ((X × X) ⊕ X)) (i j : X) :
    ((frame W R v)ᵀ * frame W R w) i j =
      kernel b z i j * kernel (a-b) (tags a b z) (v i) (w j) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,← rep_entry hw,← rep_entry hr,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [frame,transpose_apply,Matrix.of_apply]
  ring

omit [Fintype X] in
theorem same_gram (hw : repr (kernel b z) W)
    (hr : repr (kernel (a-b) (tags a b z)) R) (x) :
    (frame W R (same x))ᵀ * frame W R (same x) = kernel b z := by
  ext i j
  rw [frame_entry hw hr,show kernel (a-b) (tags a b z) (same x i) (same x j) = 1 from
    g_diag _ _,mul_one]

omit [Fintype X] in
theorem move_gram (hw : repr (kernel b z) W)
    (hr : repr (kernel (a-b) (tags a b z)) R) (x) :
    (frame W R (move x))ᵀ * frame W R (move x) = kernel a z := by
  ext i j
  rw [frame_entry hw hr]
  exact g_pair _ _ (z x) (z i) (z j)

variable {F : Matrix X I ℝ} {S₀ S₁ : X → Matrix X I ℝ}

omit [Fintype I] in
theorem left_frame (hb : 0 ≤ b) (hab : b < a) (hw : repr (kernel b z) W)
    (hr : repr (kernel (a-b) (tags a b z)) R)
    (hs : Fit z b F S₀) (ht : Fit z a F S₁) (x y) :
    ((frame W R (same x) * S₀ x)ᵀ * frame W R (move y)) =
      kernel (delta a b) z x y • ((S₁ y)ᵀ * kernel a z) := by
  rw [transpose_mul,Matrix.mul_assoc]
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,← transpose_transpose (kernel a z),
    ← transpose_mul,transpose_apply,sym (kernel_pos (hb.trans hab.le) z),
    ht,Matrix.mul_apply]
  simp only [frame_entry hw hr,transpose_apply,same]
  simp only [← mul_assoc,← Finset.sum_mul]
  have h0 : ∑ k, S₀ x k i * kernel b z k j = kernel b z j x * F j i := by
    rw [← hs,Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rw [mul_comm]
    exact congrArg (· * S₀ x k i) (g_flip _ _ _)
  rw [h0]
  change gauss b (z j) (z x) * F j i * gauss (a-b) (offset a b (z x))
    (shifted a b (z y) (z j)) = gauss (delta a b) (z x) (z y) * gauss a (z j) (z y) * F j i
  rw [mul_right_comm,g_flip _ (offset _ _ _),g_cross hab,g_flip _ (z y)]

end LogRank.Angle
