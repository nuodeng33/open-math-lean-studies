module

public import LogRank.BrookAct
public import LogRank.BrookGradTransfer

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression Real
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {M : Matrix I (I × I) ℝ} {r : ℝ} {w V' b' a g' : I → ℝ}

namespace Driver

def head (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ)
    (w V' b' a : I → ℝ) (o : I) (P : FieldOf I) : FieldOf I :=
  start a P o + (V' o:ℂ) • shift M d w (nozzle r V') (start (b'/V') P) o

theorem expand (P : FieldOf I) :
    driver M d r w V' b' a P =
      raiseOne (fun i => head M d r w V' b' a i P) := by
  simp only [driver,countOp,fire,raiseOne,head,mul_add,sum_add_distrib]

theorem head_constant (i : I) : ConstantOp (head M d r w V' b' a i) := by
  unfold head start shift treat
  refine ((ConstantOp.letter i).smul _).plus (ConstantOp.smul ?_ _)
  refine ConstantOp.sum _ fun n _ => ?_
  refine ConstantOp.sum _ fun j _ => ?_
  exact ConstantOp.sum _ fun x _ =>
    ((ConstantOp.word x).after ((ConstantOp.letter j).smul _)).smul _

theorem head_within (hf : Within k F) (i : I) :
    Within (k-1) (head M d r w V' b' a i F) := by
  refine ((hf.part i).smul _).add (Within.smul ?_ _)
  refine Within.sum _ fun n _ => Within.sum _ fun j _ => Within.sum _ fun x _ => ?_
  exact ((within_wordPart ((hf.part j).smul _) x).mono (Nat.sub_le _ _)).smul _

end Driver

end LogRank.Square.Fast.Brook
