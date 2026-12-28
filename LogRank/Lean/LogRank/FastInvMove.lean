module

public import LogRank.FastInvCoupon

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d h : ℕ}

variable (r : ℝ) (G H P : Op Z d) (f : Coef Z d)

theorem cuts_dot (x : Tape (Key Z d) h) (u : Coef Z d) :
    cuts G f h x ⬝ᵥ u = f ⬝ᵥ mix (mixChain (fun i => G.col (x i))) u := by
  induction h generalizing f with
  | zero => rw [cuts,mixChain,one_mix]
  | succ h ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective x
    change cuts G f _ (Match.cons i x) ⬝ᵥ u = _
    rw [cuts_cons,ih,take_dot,mixChain,mix_assoc]
    rfl

theorem cuts_read (x : Tape (Key Z d) h) (u : Coef Z d) :
    cuts G f h x ⬝ᵥ u =
    read G (takeCol (Matrix.of (fun i (_ : Unit) => u i)) () f) h x := by
  rw [cuts_dot,read,take_dot,mix_comm]
  rfl

theorem lift_move (x : Tape (Key Z d) h) (s : ℕ) (y : Tape (Option (Key Z d)) s) :
    liftT r H (cuts (G * P) f h x) s y =
      ∑ i, factor Pᵀ h x i * liftT r H (cuts G f h i) s y := by
  simp only [liftT,read]
  simp only [cuts_read]
  rw [read_reshape]
  simp only [mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem jets_move (s h : ℕ) (g : Option (Key Z d) → ℂ) :
    (fun x => jets r (G*P) H f s h x g) =
      applyC (factor Pᵀ h) (fun x => jets r G H f s h x g) := by
  funext x
  unfold jets
  rw [funext (lift_move r G H P f x s)]
  exact poly_linear _ _ _

theorem joined_move (T : Bi Z d) (s h : ℕ) :
    joined r (G*P) H T f s h =
      joined r G H (T * kronecker Pᵀ Pᵀ) f s h := by
  funext x g
  have he : (fun a => doubled r (G*P) H f s h a g) = ct
      (applyC (factor Pᵀ h) (fun x => jets r G H f s h x g))
      (applyC (factor Pᵀ h) (fun x => jets r G H f s h x g)) := by
    rw [← jets_move]
    rfl
  rw [joined,he,stack_pair]
  rfl

theorem joined_form (T : Bi Z d) (s h : ℕ) (y : Tape (Key Z d) h) :
    Form (s+s) (joined r G H T f s h y) :=
  Form.act (X := doubled r G H f s h)
    (fun a => Form.mul ⟨liftT r H (cuts G f h a.1) s,rfl⟩
      ⟨liftT r H (cuts G f h a.2) s,rfl⟩) _ _

end LogRank.Square.Fast
