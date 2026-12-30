module

public import LogRank.ArcGatePower

/-! Move an arbitrary rectangular map out of all marked slots at once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

variable {I K : Type} {h : ℕ} [Fintype I]

theorem read_marks (H : Matrix (Key Z d) I ℝ) (M : Matrix I K ℝ)
    (f : Coef Z d) (n : ℕ) :
    read (H*M) f n = tensorMap Mᵀ n *ᵥ read H f n := by
  induction n generalizing f with
  | zero =>
    funext y
    simp [read_nil,mulVec,dotProduct,tensorMap]
  | succ n ih =>
    funext y
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective y
    change read _ _ _ (Match.cons i x) =
      (tensorMap Mᵀ (n+1) *ᵥ read H f (n+1)) (Match.cons i x)
    rw [read_step,tensor_apply]
    simp only [ih,Matrix.mul_apply,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [show (fun t => read H f (n+1) (Match.cons j t)) =
        fun t => ∑ a, H a j * read H (slice f a) n t from funext (read_step H f j)]
    simp only [mulVec,dotProduct,mul_sum,transpose_apply]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem marked_dot (M : Matrix (Key Z d) I ℝ) (f : Coef Z d)
    (x : Tape I h) (u : Coef Z d) :
    cuts M f h x ⬝ᵥ u = f ⬝ᵥ mix (mixChain (fun i => M.col (x i))) u := by
  induction h generalizing f with
  | zero => rw [cuts,mixChain,one_mix]
  | succ h ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective x
    change cuts M f _ (Match.cons i x) ⬝ᵥ u = _
    rw [cuts_cons,ih,take_dot,mixChain,mix_assoc]
    rfl

omit [Fintype I] in
theorem marked_read (M : Matrix (Key Z d) I ℝ) (f : Coef Z d)
    (x : Tape I h) (u : Coef Z d) :
    cuts M f h x ⬝ᵥ u =
      read M (takeCol (Matrix.of (fun i (_ : Unit) => u i)) () f) h x := by
  rw [marked_dot,read,take_dot,mix_comm]
  rfl

theorem lift_marks (r : ℝ) (A : Matrix (Key Z d) I ℝ) (M : Matrix I K ℝ)
    (H : Op Z d) (f : Coef Z d) (x : Tape K h) (s : ℕ) (y : Tape (Option (Key Z d)) s) :
    liftT r H (cuts (A*M) f h x) s y =
      ∑ i, tensorMap Mᵀ h x i * liftT r H (cuts A f h i) s y := by
  simp only [liftT,read]
  simp only [marked_read]
  rw [read_marks]
  simp only [mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem strokes_move (r : ℝ) (A : Matrix (Key Z d) I ℝ) (M : Matrix I K ℝ)
    (H : Op Z d) (f : Coef Z d) (s h : ℕ) (g : Option (Key Z d) → ℂ) :
    (fun x => strokes r (A*M) H f s h x g) =
      applyC (tensorMap Mᵀ h) (fun x => strokes r A H f s h x g) := by
  funext x
  unfold strokes
  rw [funext (lift_marks r A M H f x s)]
  exact poly_linear _ _ _

end GateProof

end LogRank.Square.Fast.Arc
