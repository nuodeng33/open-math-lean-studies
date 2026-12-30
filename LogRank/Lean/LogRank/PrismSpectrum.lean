module

public import LogRank.ForkRanked
public import LogRank.Protocol

/-! The spectrum of the real zero-one encoding has size exactly the
ordinary real communication rank of the associated XOR table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Prism

open Finset Matrix
open scoped Classical
open LogRankConjecture LogRank.Fork

variable {n : ℕ}

def table (f : Cube n → Bool) (x y : Cube n) : Bool := f (x+y)

def scalar (f : Cube n → Bool) (x : Cube n) (_ : Unit) : ℝ :=
  if f x then 1 else 0

def spec (f : Cube n → Bool) : Finset (Cube n) :=
  univ.filter fun z => fourier (walsh n) (scalar f) z ≠ 0

private theorem synthesis {G L : Type} [Fintype G] [AddCommGroup G]
    (W : Frame G) (f : G → L → ℝ) (x : G) (l : L) :
    f x l = ∑ z, W.char z x * fourier W f z l := by
  have hc (y : G) : (∑ z, W.char z x * W.char z y) =
      if x = y then (Fintype.card G : ℝ) else 0 := by
    rw [← W.gram]
    exact sum_congr rfl fun z _ => congrArg₂ (· * ·) (W.symm z x) (W.symm z y)
  have hp : (Fintype.card G:ℝ) ≠ 0 := by positivity
  symm
  calc
    _ = (Fintype.card G:ℝ)⁻¹ * ∑ y, (∑ z, W.char z x * W.char z y) * f y l := by
      simp only [fourier,Finset.mul_sum,Finset.sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [hc,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
      rw [inv_mul_cancel_left₀ hp]

theorem rebuild (f : Cube n → Bool) (x : Cube n) :
    scalar f x () = ∑ z ∈ spec f, (walsh n).char z x * fourier (walsh n) (scalar f) z () := by
  apply (synthesis (walsh n) (scalar f) x ()).trans
  symm
  apply sum_subset (subset_univ _)
  intro z _ hz
  have he : fourier (walsh n) (scalar f) z = 0 := by
    by_contra h
    exact hz (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [he,Pi.zero_apply,mul_zero]

theorem char_add (z x y : Cube n) :
    (walsh n).char z (x+y) = (walsh n).char z x * (walsh n).char z y := by
  rw [(walsh n).symm z (x+y),(walsh n).mult,(walsh n).symm x z,(walsh n).symm y z]

theorem spec_rank (f : Cube n → Bool) :
    (spec f).card = (commMatrix (table f)).rank := by
  apply le_antisymm
  · have he : translates (scalar f) =
        (commMatrix (table f)).submatrix id (fun z : Cube n × Unit => z.1) := rfl
    apply (translate_rank (walsh n) (scalar f)).trans
    rw [he]
    exact rank_submatrix_le _ _ _
  let U : Matrix (Cube n) ↥(spec f) ℝ :=
    Matrix.of fun x z => (walsh n).char z.val x
  let V : Matrix ↥(spec f) (Cube n) ℝ :=
    Matrix.of fun z y => (walsh n).char z.val y * fourier (walsh n) (scalar f) z.val ()
  have he : commMatrix (table f) = U * V := by
    ext x y
    change scalar f (x+y) () = _
    rw [rebuild,← Finset.sum_attach (spec f),attach_eq_univ,Matrix.mul_apply]
    exact sum_congr rfl fun z _ => by simp only [U,V,of_apply,char_add,mul_assoc]
  rw [he]
  exact (rank_mul_le_left U V).trans ((rank_le_card_width U).trans_eq (Fintype.card_coe _))

end LogRank.Prism
