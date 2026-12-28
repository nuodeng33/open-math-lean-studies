module

public import LogRank.GramCredit

/-! Combining two different kernels on the same sign column.
There is a positive cross term in the reciprocal price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def slice (A : Matrix I I ℝ) (x : I) (f : I → ℝ) (c : ℝ) :=
  vecMulVec (A.col x) (A.col x) + c • vecMulVec (signal A x f) (signal A x f)

def mix (c d : ℝ) := c+d+4*c*d

variable {x : I} {f : I → ℝ} {c d : ℝ}

omit [Fintype I] in
theorem slice_psd (A : Matrix I I ℝ) (x : I) (f : I → ℝ) (hc : 0 ≤ c) :
    (slice A x f c).PosSemidef :=
  (outer _).add ((outer _).smul hc)

omit [Fintype I] in
theorem credit.slice_le (hc : credit A x f c) : (A - slice A x f c).PosSemidef := by
  rw [slice,← sub_sub]
  exact hc.2

omit [Fintype I] in
theorem slice_entry (A : Matrix I I ℝ) (x i j : I) (f : I → ℝ) (c : ℝ) :
    slice A x f c i j = A i x * A j x * (1 + c * ((f i - f x)*(f j-f x))) := by
  simp only [slice,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,signal,col_apply]
  ring

theorem delta_sq {u v w : ℝ} (hu : u^2 = 1) (hv : v^2 = 1) (hw : w^2 = 1) :
    ((u-w)*(v-w))^2 = 4*((u-w)*(v-w)) := by
  have h (t : ℝ) (ht : t^2 = 1) : (t-w)^2 = (-2*w)*(t-w) := by
    linarith only [ht,hw]
  rw [mul_pow,h u hu,h v hv,← mul_mul_mul_comm,← sq,mul_pow,hw]
  ring

omit [Fintype I] in
theorem slice_product (A B : Matrix I I ℝ) (x : I) (hf : ∀ i, f i ^ 2 = 1) (c d : ℝ) :
    (slice A x f c).hadamard (slice B x f d) =
      slice (A.hadamard B) x f (mix c d) := by
  ext i j
  rw [hadamard_apply,slice_entry,slice_entry,slice_entry,hadamard_apply,hadamard_apply]
  unfold mix
  linear_combination
    A i x * A j x * B i x * B j x * c * d * delta_sq (hf i) (hf j) (hf x)

omit [Fintype I] in
theorem credit.product (ha : credit A x f c) (hb : credit B x f d)
    (hf : ∀ i, f i ^ 2 = 1) : credit (A.hadamard B) x f (mix c d) := by
  have hn : 0 ≤ mix c d := by
    have := ha.1
    have := hb.1
    unfold mix
    positivity
  have hb' : B.PosSemidef := by
    simpa only [sub_add_cancel] using hb.slice_le.add (slice_psd B x f hb.1)
  have hh := (ha.slice_le.hadamard hb').add ((slice_psd A x f ha.1).hadamard hb.slice_le)
  refine ⟨hn,?_⟩
  rw [centerGram,sub_sub,← slice,← slice_product _ _ _ hf]
  convert hh using 1
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,hadamard_apply]
  ring

theorem mix_succ (c d : ℝ) : 1 + 4 * mix c d = (1+4*c) * (1+4*d) := by
  unfold mix
  ring

omit [Fintype X] in
theorem credit.join {x : X} {f : X → ℝ} (hf : ∀ i, f i ^ 2 = 1)
    (ha : credit (kernel a z) x f c) (hb : credit (kernel b z) x f d) :
    credit (kernel (a+b) z) x f (mix c d) := by
  have he : (kernel a z).hadamard (kernel b z) = kernel (a+b) z := by
    ext i j
    exact g_add a b (z i) (z j)
  rw [← he]
  exact ha.product hb hf

def repeated (n : ℕ) (c : ℝ) := ((1+4*c)^n-1)/4

omit [Fintype X] in
theorem credit.times {x : X} {f : X → ℝ} (hf : ∀ i, f i ^ 2 = 1)
    (h : credit (kernel a z) x f c) (n : ℕ) :
    credit (kernel (n*a) z) x f (repeated n c) := by
  induction n with
  | zero =>
    have he : centerGram (kernel ((0:ℕ)*a) z) x = 0 := by
      ext i j
      simp [centerGram,vecMulVec_apply,kernel,gauss]
    refine ⟨by simp [repeated],?_⟩
    simpa only [he,show repeated 0 c = 0 by simp [repeated],zero_smul,sub_zero] using
      (PosSemidef.zero : PosSemidef (0 : Matrix X X ℝ))
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,
      show repeated (n+1) c = mix (repeated n c) c by rw [repeated,repeated,mix,pow_succ];ring]
    exact credit.join hf ih h

end LogRank.Angle
