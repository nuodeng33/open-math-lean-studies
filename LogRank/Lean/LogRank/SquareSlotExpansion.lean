module

public import LogRank.SquareSlotPiece

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d k l : ℕ} {f g : Key Z d → ℝ}

omit [Fintype Z] in
theorem nil_merge (x y : Key Z d) :
    merge Z d (empty Z d) (x,y) = Jet.one Z d x * Jet.one Z d y := by
  by_cases hx : x = empty Z d
  · rw [hx,merge_left]
    by_cases hy : y = empty Z d
    · simp [Jet.one,hy]
    simp [Jet.one,hy,Ne.symm hy]
  rw [merge_zero]
  · simp [Jet.one,hx]
  intro he
  exact hx (Subtype.ext (List.append_eq_nil_iff.mp he.symm).1)

theorem concat_nil (f g : Key Z d → ℝ) : concat f g (empty Z d) =
    f (empty Z d)*g (empty Z d) := by
  simp only [concat,mulVec,dotProduct,Fintype.sum_prod_type,nil_merge,Moment.tens]
  simp [Jet.one,ite_mul]

theorem read_expansion {H : Op Z d} (hz : ∀ i, H (empty Z d) i = 0)
    (hf : DegreeLE f k) (hg : DegreeLE g l) (hd : k+l ≤ d)
    (n : ℕ) (y : Tape (Key Z d) n) :
    read H (concat f g) n y = ∑ p : Pattern n, raw H p f g y := by
  induction n generalizing f g with
  | zero =>
    rw [Fintype.sum_unique,read_nil,concat_nil]
    exact (raw_nil H f g y).symm
  | succ n ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective y
    change read H (concat f g) _ (Match.cons i x) =
      ∑ p : Pattern (n+1), raw H p f g (Match.cons i x)
    rw [read_product_step H (hf.fits hg hd) i (hz i),Pattern.partition]
    simp only [raw_left,raw_right,raw_share]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [sum_comm (f := fun p a => H a i * raw H p (slice f a) g x)]
      simp only [ih (slice_degree hf _) hg,mul_sum]
    · rw [sum_comm (f := fun p b => H b i * raw H p f (slice g b) x)]
      simp only [ih hf (slice_degree hg _),mul_sum]
    · rw [sum_comm (f := fun p a => shared H i a * raw H p (slice f a.1) (slice g a.2) x)]
      simp only [ih (slice_degree hf _) (slice_degree hg _),mul_sum]

end LogRank.Square
