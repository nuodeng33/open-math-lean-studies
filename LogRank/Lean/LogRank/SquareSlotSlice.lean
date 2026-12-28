module

public import LogRank.SquareSlotPower

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z I : Type} [Fintype Z] {d n k : ℕ}

def slice (f : Key Z d → ℝ) (a b : Key Z d) : ℝ := (cut Z d *ᵥ f) (a,b)

theorem slice_empty (f : Key Z d → ℝ) : slice f (empty Z d) = f := by
  funext b
  simp [slice,mulVec,dotProduct,cut_left,ite_mul]

theorem slice_right (f : Key Z d → ℝ) (a : Key Z d) :
    slice f a (empty Z d) = f a := by
  simp [slice,mulVec,dotProduct,cut_right,ite_mul]

theorem slice_shrink {f : Key Z d → ℝ} (hf : DegreeLE f k) (a b : Key Z d)
    (h : k < a.val.length + b.val.length) : slice f a b = 0 := by
  refine sum_eq_zero fun w _ => ?_
  by_cases e : a.val.length + b.val.length = w.val.length
  · exact mul_eq_zero_of_right _ (hf w (e ▸ h))
  exact mul_eq_zero_of_left (cut_length _ _ _ e) _

theorem slice_degree {f : Key Z d → ℝ} (hf : DegreeLE f k) (a : Key Z d) :
    DegreeLE (slice f a) k :=
  fun b hb => slice_shrink hf a b (by omega)

theorem slice_en (f : Key Z d → ℝ) : ∑ a, en (slice f a) ≤ 4^d * en f := by
  have he : en (cut Z d *ᵥ f) ≤ 4^d * en f := cut_bound f
  rw [en_prod] at he
  exact he

theorem chain_step (u : Fin (n+1) → Key Z d → ℝ) :
    mixChain u = mix (u 0) (mixChain (fun i => u i.succ)) := by
  rw [mixChain]

theorem read_nil (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (y : Tape I 0) :
    read H f 0 y = f (empty Z d) := by
  rw [read,mixChain]
  simp [dotProduct,Jet.one,mul_ite]

theorem read_one (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (y : Tape I 1) :
    read H f 1 y = (Hᵀ *ᵥ f) (y 0) := by
  rw [read,mixChain,mixChain,mix_one,dotProduct_comm]
  rfl

theorem read_step (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (i : I) (y : Tape I n) :
    read H f (n+1) (Match.cons i y) = ∑ a, H a i * read H (slice f a) n y := by
  simp only [read,chain_step,Match.cons_zero,Match.cons_succ,mix,adjoint,transpose_transpose]
  simp only [dotProduct,Fintype.sum_prod_type,Moment.tens,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  exact mul_left_comm _ _ _

theorem read_step_id (f : Key Z d → ℝ) (a : Key Z d) (y : Tape (Key Z d) n) :
    read 1 f (n+1) (Match.cons a y) = read 1 (slice f a) n y := by
  simp [read_step,Matrix.one_apply,ite_mul]

theorem read_reshape (H B : Matrix (Key Z d) (Key Z d) ℝ)
    (f : Key Z d → ℝ) (n : ℕ) :
    read (H*B) f n = factor Bᵀ n *ᵥ read H f n := by
  induction n generalizing f with
  | zero =>
    funext y
    simp [read_nil,mulVec,dotProduct,factor]
  | succ n ih =>
    funext y
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective y
    change read _ _ _ (Match.cons i x) = (factor Bᵀ (n+1) *ᵥ read H f (n+1)) (Match.cons i x)
    rw [read_step,factor_apply]
    simp only [ih,Matrix.mul_apply,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [show (fun t => read H f (n+1) (Match.cons j t)) =
        fun t => ∑ a, H a j * read H (slice f a) n t from funext (read_step H f j)]
    simp only [mulVec,dotProduct,mul_sum,transpose_apply]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun w _ => by ring

end LogRank.Square
